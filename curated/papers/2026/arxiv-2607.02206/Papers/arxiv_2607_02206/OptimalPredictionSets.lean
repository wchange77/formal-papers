module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02206.LagrangianDuality
public import Papers.arxiv_2607_02206.ProblemEquivalences
public import Papers.arxiv_2607_02206.ThresholdReformulation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Compact

/-!
# Explicit Population-Optimal Prediction Sets via Lagrangian Strong Duality

This module completes Section 3.2 (`03_optimality.tex:135-163`), Appendix A.4
(`06_appendix.tex:158-177`), and Appendix B.5 (`06_appendix.tex:521-851`) of Zheng and Jin
(2026), *"Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and Conformal
Prediction"* (`arXiv:2607.02206v1`):

* Expected Lagrangian dual objective $D(\beta) := \mathbb{E}[m_\beta(X)] - \beta(1 - \alpha)$,
  weak duality for both randomized `RA-CPO-2'-Rand` and deterministic `RA-CPO-2'`, convexity,
  coercivity on $[0, \infty)$ for $\alpha \in (0, 1)$, and existence of a dual minimizer
  $\beta^* \ge 0$.
* Expected right and left derivatives of $F(\beta) := \mathbb{E}[m_\beta(X)]$ via dominated
  convergence, yielding the attainable coverage interval
  $1 - \alpha \in [\mathbb{E}[t_{\mathrm{low}}(X, \beta^*)],
  \mathbb{E}[t_{\mathrm{high}}(X, \beta^*)]]$ at any dual minimizer $\beta^* \ge 0$.
* Explicit exogenous-seed endpoint mixture $t^*(x, \xi)$ solving `RA-CPO-2'-Rand` with exact
  binding coverage $\mathbb{E}[t^*(X, \Xi)] = 1 - \alpha$ and strong duality
  $\mathbb{E}[\theta(X, t^*(X, \Xi))] = D(\beta^*)$ (Theorem A.6), together
  with induced optimality in `RA-CPO-2-Rand`, `RA-CPO-1-Rand`, and `RA-DPO-Rand`.
* Deterministic coverage allocation rule $g(x, \beta)$ (`gOpt`) and explicit optimal threshold
  prediction sets $C^*(x, a) = \{y \in \mathcal{Y} \mid u(a, y) \ge \gamma(x, g(x, \beta^*), a)\}$
  under almost-sure uniqueness of the pointwise Lagrangian maximizer (Theorem 3.4),
  together with induced optimality in `RA-CPO-2`, `RA-CPO-1`, and `RA-DPO`.

## Main declarations

* `Papers.arxiv_2607_02206.dualExpectation`, `Papers.arxiv_2607_02206.dualObjective`:
  expected dual function $F(\beta)$ and dual objective $D(\beta)$.
* `Papers.arxiv_2607_02206.weak_duality_raCPO2'Rand`,
  `Papers.arxiv_2607_02206.weak_duality_raCPO2'`,
  `Papers.arxiv_2607_02206.exists_dual_minimizer`,
  `Papers.arxiv_2607_02206.one_sub_alpha_mem_Icc_at_dual_minimizer`: weak duality, dual minimizer
  existence, and first-order optimality interval.
* `Papers.arxiv_2607_02206.seedMixtureRule`,
  `Papers.arxiv_2607_02206.exists_seedMixture_optimal_raCPO2'Rand`,
  `Papers.arxiv_2607_02206.exists_seedMixture_optimal_raCPO_rand`: Theorem
  A.6 and randomized `RA-CPO`/`RA-DPO` optimality.
* `Papers.arxiv_2607_02206.gOpt`, `Papers.arxiv_2607_02206.gOptUI`,
  `Papers.arxiv_2607_02206.exists_deterministic_optimal_raCPO2'`,
  `Papers.arxiv_2607_02206.exists_deterministic_optimal_raCPO`: Eq. (3.3), Theorem
  3.4, Eq. (3.4), and Section 3.2 summary identities.

## Source correspondence

* `03_optimality.tex` & `06_appendix.tex`:
  - Eq. (3.3) (`03_optimality.tex:137`): `gOpt`, `gOptUI`.
  - Theorem 3.4 & Eq. (3.4) (`03_optimality.tex:145-163`,
    proof `06_appendix.tex:524`): `exists_deterministic_optimal_raCPO2'`,
    `exists_deterministic_optimal_raCPO`.
  - Theorem A.6 (`06_appendix.tex:165-176`, proof `06_appendix.tex:528-851`):
    `dualExpectation`, `dualObjective`, `weak_duality_raCPO2'Rand`, `exists_dual_minimizer`,
    `tendsto_rightQuot_dualExpectation_nhdsGT`, `tendsto_leftQuot_dualExpectation_nhdsGT`,
    `one_sub_alpha_mem_Icc_at_dual_minimizer`, `seedMixtureRule`,
    `exists_seedMixture_optimal_raCPO2'Rand`, `exists_seedMixture_optimal_raCPO_rand`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02206

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

section DualDefs

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Expected pointwise Lagrangian supremum $F(\beta) := \mathbb{E}_P[m_\beta(X)]$. -/
@[nolint defsWithUnderscore]
noncomputable def dualExpectation (P : Measure Ω) (X : Ω → 𝒳)
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max β : ℝ) : ℝ :=
  ∫ ω, mBeta κ u u_max β (X ω) ∂P

/-- Definitional equality for `Papers.arxiv_2607_02206.dualExpectation`. -/
theorem dualExpectation_def (P : Measure Ω) (X : Ω → 𝒳)
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max β : ℝ) :
    dualExpectation P X κ u u_max β = ∫ ω, mBeta κ u u_max β (X ω) ∂P := by
  rfl

/-- Lagrangian dual objective $D(\beta) := \mathbb{E}_P[m_\beta(X)] - \beta(1 - \alpha)$. -/
@[nolint defsWithUnderscore]
noncomputable def dualObjective (P : Measure Ω) (X : Ω → 𝒳)
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max α β : ℝ) : ℝ :=
  dualExpectation P X κ u u_max β - β * (1 - α)

/-- Definitional equality for `Papers.arxiv_2607_02206.dualObjective`. -/
theorem dualObjective_def (P : Measure Ω) (X : Ω → 𝒳)
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max α β : ℝ) :
    dualObjective P X κ u u_max α β = dualExpectation P X κ u u_max β - β * (1 - α) := by
  rfl

end DualDefs

section WeakDuality

private lemma u_min_le_u_max_of_kernel {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Nonempty 𝒜] [MeasurableSpace 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → 𝒳)
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    u_min ≤ u_max := by
  let _ : Nonempty Ω := Measure.nonempty_of_neZero P
  let x₀ : 𝒳 := X (Classical.arbitrary Ω)
  let _ : Nonempty (𝒜 → 𝒴) := Measure.nonempty_of_neZero (κ x₀)
  obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
  let y₀ : 𝒜 → 𝒴 := Classical.arbitrary (𝒜 → 𝒴)
  exact (hmin a₀ (y₀ a₀)).trans (hmax a₀ (y₀ a₀))

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

private lemma integrable_theta_comp_rand (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Ξ : Ω → unitInterval} (hX : Measurable X) (hΞ : Measurable Ξ)
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {t : 𝒳 × unitInterval → unitInterval} (ht : Measurable t) :
    Integrable (fun ω ↦ theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ)) P := by
  have hmeas : Measurable fun ω ↦ theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) :=
    (measurable_theta_prod κ hu u_max).comp (hX.prodMk (ht.comp (hX.prodMk hΞ)))
  exact Integrable.of_mem_Icc u_min u_max hmeas.aemeasurable
    (ae_of_all P fun ω ↦
      ⟨u_min_le_theta κ hu hmin hmax (t (X ω, Ξ ω)).2,
       theta_le_u_max κ hu hmin hmax (t (X ω, Ξ ω)).2⟩)

private lemma integrable_theta_comp_det (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {t : 𝒳 → unitInterval} (ht : Measurable t) :
    Integrable (fun ω ↦ theta κ u u_max (X ω) (t (X ω) : ℝ)) P := by
  have hmeas : Measurable fun ω ↦ theta κ u u_max (X ω) (t (X ω) : ℝ) :=
    (measurable_theta_prod κ hu u_max).comp (hX.prodMk (ht.comp hX))
  exact Integrable.of_mem_Icc u_min u_max hmeas.aemeasurable
    (ae_of_all P fun ω ↦
      ⟨u_min_le_theta κ hu hmin hmax (t (X ω)).2,
       theta_le_u_max κ hu hmin hmax (t (X ω)).2⟩)

/-- Weak duality upper bound for randomized conditional coverage rules: for every `β ≥ 0` and
every measurable `t : 𝒳 × unitInterval → unitInterval` with `1 - α ≤ ∫ ω, t(X ω, Ξ ω) dP`,
`∫ ω, theta κ u u_max (X ω) (t (X ω, Ξ ω)) ∂P ≤ dualObjective P X κ u u_max α β`. -/
theorem weak_duality_raCPO2'Rand {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Ξ : Ω → unitInterval} (hX : Measurable X) (hΞ : Measurable Ξ)
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α β : ℝ} (hβ : 0 ≤ β) {t : 𝒳 × unitInterval → unitInterval} (ht : Measurable t)
    (hcov : 1 - α ≤ ∫ ω, (t (X ω, Ξ ω) : ℝ) ∂P) :
    ∫ ω, theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) ∂P ≤ dualObjective P X κ u u_max α β := by
  have hθ_int := integrable_theta_comp_rand P hX hΞ κ hu hmin hmax ht
  have ht_int : Integrable (fun ω ↦ (t (X ω, Ξ ω) : ℝ)) P :=
    Integrable.of_mem_Icc 0 1
      (measurable_subtype_coe.comp (ht.comp (hX.prodMk hΞ))).aemeasurable
      (ae_of_all P fun ω ↦ (t (X ω, Ξ ω)).2)
  have hm_int := integrable_mBeta P hX κ hu hmin hmax β
  have hle_sum :
      ∫ ω, (theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) + β * (t (X ω, Ξ ω) : ℝ)) ∂P ≤
        dualExpectation P X κ u u_max β :=
    integral_mono (hθ_int.add (ht_int.const_mul β)) hm_int fun ω ↦
      theta_add_le_mBeta κ hu hmin hmax (t (X ω, Ξ ω)).2
  rw [integral_add hθ_int (ht_int.const_mul β), integral_const_mul] at hle_sum
  have hmul : β * (1 - α) ≤ β * ∫ ω, (t (X ω, Ξ ω) : ℝ) ∂P :=
    mul_le_mul_of_nonneg_left hcov hβ
  rw [dualObjective_def]
  linarith

/-- Weak duality upper bound for deterministic conditional coverage rules: for every `β ≥ 0` and
every measurable `t : 𝒳 → unitInterval` with `1 - α ≤ ∫ ω, t(X ω) dP`,
`∫ ω, theta κ u u_max (X ω) (t (X ω)) ∂P ≤ dualObjective P X κ u u_max α β`. -/
theorem weak_duality_raCPO2' {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α β : ℝ} (hβ : 0 ≤ β) {t : 𝒳 → unitInterval} (ht : Measurable t)
    (hcov : 1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P) :
    ∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P ≤ dualObjective P X κ u u_max α β := by
  have hθ_int := integrable_theta_comp_det P hX κ hu hmin hmax ht
  have ht_int : Integrable (fun ω ↦ (t (X ω) : ℝ)) P :=
    Integrable.of_mem_Icc 0 1 (measurable_subtype_coe.comp (ht.comp hX)).aemeasurable
      (ae_of_all P fun ω ↦ (t (X ω)).2)
  have hm_int := integrable_mBeta P hX κ hu hmin hmax β
  have hle_sum :
      ∫ ω, (theta κ u u_max (X ω) (t (X ω) : ℝ) + β * (t (X ω) : ℝ)) ∂P ≤
        dualExpectation P X κ u u_max β :=
    integral_mono (hθ_int.add (ht_int.const_mul β)) hm_int fun ω ↦
      theta_add_le_mBeta κ hu hmin hmax (t (X ω)).2
  rw [integral_add hθ_int (ht_int.const_mul β), integral_const_mul] at hle_sum
  have hmul : β * (1 - α) ≤ β * ∫ ω, (t (X ω) : ℝ) ∂P :=
    mul_le_mul_of_nonneg_left hcov hβ
  rw [dualObjective_def]
  linarith

end WeakDuality

section DualConvexityAndMinimizer

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- `β ↦ dualExpectation P X κ u u_max β` is $1$-Lipschitz on `ℝ`. -/
theorem dualExpectation_lipschitz {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β β' : ℝ) :
    |dualExpectation P X κ u u_max β' - dualExpectation P X κ u u_max β| ≤ |β' - β| := by
  have hm' := integrable_mBeta P hX κ hu hmin hmax β'
  have hm := integrable_mBeta P hX κ hu hmin hmax β
  rw [dualExpectation_def, dualExpectation_def, ← integral_sub hm' hm]
  calc |∫ ω, (mBeta κ u u_max β' (X ω) - mBeta κ u u_max β (X ω)) ∂P|
      ≤ ∫ ω, |mBeta κ u u_max β' (X ω) - mBeta κ u u_max β (X ω)| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, |β' - β| ∂P :=
        integral_mono (hm'.sub hm).abs (integrable_const _) fun _ ↦
          mBeta_lipschitz κ hu hmin hmax β β'
    _ = |β' - β| := by simp [probReal_univ]

/-- Continuity of `β ↦ dualExpectation P X κ u u_max β`. -/
theorem continuous_dualExpectation {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Continuous (dualExpectation P X κ u u_max) :=
  LipschitzWith.continuous (K := 1) <| lipschitzWith_iff_dist_le_mul.mpr fun β' β ↦ by
    simpa [Real.dist_eq] using dualExpectation_lipschitz hX κ hu hmin hmax β β'

/-- Continuity of `β ↦ dualObjective P X κ u u_max α β`. -/
theorem continuous_dualObjective {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (α : ℝ) :
    Continuous (dualObjective P X κ u u_max α) := by
  have heq : dualObjective P X κ u u_max α =
      fun β ↦ dualExpectation P X κ u u_max β - β * (1 - α) := rfl
  rw [heq]
  exact (continuous_dualExpectation hX κ hu hmin hmax).sub (continuous_id.mul continuous_const)

/-- Convexity of `β ↦ dualObjective P X κ u u_max α β` on `ℝ`. -/
theorem dualObjective_convexOn {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (α : ℝ) :
    ConvexOn ℝ Set.univ (dualObjective P X κ u u_max α) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hm₁ := integrable_mBeta P hX κ hu hmin hmax β₁
  have hm₂ := integrable_mBeta P hX κ hu hmin hmax β₂
  have hm_comb := integrable_mBeta P hX κ hu hmin hmax (a * β₁ + b * β₂)
  have hF : dualExpectation P X κ u u_max (a * β₁ + b * β₂) ≤
      a * dualExpectation P X κ u u_max β₁ + b * dualExpectation P X κ u u_max β₂ := by
    rw [dualExpectation_def, dualExpectation_def, dualExpectation_def,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hm₁.const_mul a) (hm₂.const_mul b)]
    refine integral_mono hm_comb ((hm₁.const_mul a).add (hm₂.const_mul b)) fun ω ↦ ?_
    have hconv :=
      (mBeta_convexOn κ (X ω) hu hmin hmax).2 (mem_univ β₁) (mem_univ β₂) ha hb hab
    simpa only [smul_eq_mul] using hconv
  simp only [dualObjective_def, smul_eq_mul]
  linarith

/-- At `β = 0`, `dualObjective P X κ u u_max α 0 = u_max`. -/
theorem dualObjective_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → 𝒳) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (α : ℝ) :
    dualObjective P X κ u u_max α 0 = u_max := by
  rw [dualObjective_def, dualExpectation_def, zero_mul, sub_zero]
  simp_rw [mBeta_zero κ hu hmin hmax]
  simp [probReal_univ]

/-- Coercivity lower bound `u_min + α * β ≤ dualObjective P X κ u u_max α β` for all `β : ℝ`. -/
theorem u_min_add_mul_le_dualObjective {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (α β : ℝ) :
    u_min + α * β ≤ dualObjective P X κ u u_max α β := by
  have hm := integrable_mBeta P hX κ hu hmin hmax β
  have hle : u_min + β ≤ dualExpectation P X κ u u_max β := by
    calc u_min + β = ∫ _ : Ω, (u_min + β) ∂P := by simp [probReal_univ]
      _ ≤ ∫ ω, mBeta κ u u_max β (X ω) ∂P :=
          integral_mono (integrable_const _) hm fun _ ↦ u_min_add_le_mBeta κ hu hmin hmax
  rw [dualObjective_def]
  linarith

/-- Existence of a dual minimizer `β* ≥ 0` on `[0, ∞)` whenever `0 < α`. -/
theorem exists_dual_minimizer (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) {α : ℝ} (hα : 0 < α) :
    ∃ βStar : ℝ, 0 ≤ βStar ∧
      ∀ β : ℝ, 0 ≤ β → dualObjective P X κ u u_max α βStar ≤ dualObjective P X κ u u_max α β := by
  have hminmax : u_min ≤ u_max := u_min_le_u_max_of_kernel P X κ hmin hmax
  let B : ℝ := (u_max - u_min) / α
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hminmax) hα.le
  have hne : (Set.Icc (0 : ℝ) B).Nonempty := ⟨0, le_rfl, hB⟩
  obtain ⟨βStar, hβ_mem, hmin_on⟩ := isCompact_Icc.exists_isMinOn hne
    (continuous_dualObjective (P := P) hX κ hu hmin hmax α).continuousOn
  refine ⟨βStar, hβ_mem.1, fun β hβ ↦ ?_⟩
  rcases le_or_gt β B with hle | hgt
  · exact hmin_on ⟨hβ, hle⟩
  · have h0 : dualObjective P X κ u u_max α βStar ≤ u_max := by
      calc dualObjective P X κ u u_max α βStar
          ≤ dualObjective P X κ u u_max α 0 := hmin_on ⟨le_rfl, hB⟩
        _ = u_max := dualObjective_zero (P := P) X κ hu hmin hmax α
    have hcoerc : u_max < dualObjective P X κ u u_max α β := by
      have hmul : u_max - u_min < α * β := by
        have := (div_lt_iff₀ hα).mp hgt
        linarith
      linarith [u_min_add_mul_le_dualObjective (P := P) hX κ hu hmin hmax α β]
    exact h0.trans hcoerc.le

end DualConvexityAndMinimizer

section ExpectedOneSidedDerivatives

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Right difference quotient of `dualExpectation` converges to `∫ ω, tHigh κ u u_max (X ω) β ∂P`
as `h ↓ 0`. -/
theorem tendsto_rightQuot_dualExpectation_nhdsGT (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Tendsto (fun h ↦ (dualExpectation P X κ u u_max (β + h) -
      dualExpectation P X κ u u_max β) / h)
      (𝓝[>] 0) (𝓝 (∫ ω, tHigh κ u u_max (X ω) β ∂P)) := by
  let F : ℝ → Ω → ℝ := fun h ω ↦
    (mBeta κ u u_max (β + h) (X ω) - mBeta κ u u_max β (X ω)) / h
  have hlim : Tendsto (fun h ↦ ∫ ω, F h ω ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, tHigh κ u u_max (X ω) β ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · refine Filter.Eventually.of_forall fun h ↦ ?_
      exact (((measurable_mBeta κ hu hmin hmax (β + h)).comp hX).sub
        ((measurable_mBeta κ hu hmin hmax β).comp hX)).div_const h |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      refine ae_of_all P fun ω ↦ ?_
      have hh_pos : 0 < h := hh
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hh_pos, div_le_one hh_pos]
      have hlip := mBeta_lipschitz κ hu hmin hmax β (β + h) (x := X ω)
      have hsub : β + h - β = h := by ring
      rwa [hsub, abs_of_pos hh_pos] at hlip
    · exact ae_of_all P fun ω ↦ tendsto_rightQuot_mBeta_nhdsGT κ (X ω) hu hmin hmax β
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hm₁ := integrable_mBeta P hX κ hu hmin hmax (β + h)
  have hm₂ := integrable_mBeta P hX κ hu hmin hmax β
  simp only [F, dualExpectation_def]
  rw [integral_div, integral_sub hm₁ hm₂]

/-- Left difference quotient of `dualExpectation` converges to `∫ ω, tLow κ u u_max (X ω) β ∂P`
as `h ↓ 0`. -/
theorem tendsto_leftQuot_dualExpectation_nhdsGT (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Tendsto (fun h ↦ (dualExpectation P X κ u u_max β -
      dualExpectation P X κ u u_max (β - h)) / h)
      (𝓝[>] 0) (𝓝 (∫ ω, tLow κ u u_max (X ω) β ∂P)) := by
  let F : ℝ → Ω → ℝ := fun h ω ↦
    (mBeta κ u u_max β (X ω) - mBeta κ u u_max (β - h) (X ω)) / h
  have hlim : Tendsto (fun h ↦ ∫ ω, F h ω ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, tLow κ u u_max (X ω) β ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · refine Filter.Eventually.of_forall fun h ↦ ?_
      exact (((measurable_mBeta κ hu hmin hmax β).comp hX).sub
        ((measurable_mBeta κ hu hmin hmax (β - h)).comp hX)).div_const h |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      refine ae_of_all P fun ω ↦ ?_
      have hh_pos : 0 < h := hh
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hh_pos, div_le_one hh_pos]
      have hlip := mBeta_lipschitz κ hu hmin hmax (β - h) β (x := X ω)
      have hsub : β - (β - h) = h := by ring
      rwa [hsub, abs_of_pos hh_pos] at hlip
    · exact ae_of_all P fun ω ↦ tendsto_leftQuot_mBeta_nhdsGT κ (X ω) hu hmin hmax β
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hm₁ := integrable_mBeta P hX κ hu hmin hmax β
  have hm₂ := integrable_mBeta P hX κ hu hmin hmax (β - h)
  simp only [F, dualExpectation_def]
  rw [integral_div, integral_sub hm₁ hm₂]

/-- First-order optimality condition at any dual minimizer `β* ≥ 0`: when `α ≤ 1`,
`1 - α` lies in `[∫ ω, tLow κ u u_max (X ω) β* ∂P, ∫ ω, tHigh κ u u_max (X ω) β* ∂P]`. -/
theorem one_sub_alpha_mem_Icc_at_dual_minimizer (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α βStar : ℝ} (hα₁ : α ≤ 1) (hβStar : 0 ≤ βStar)
    (hmin_dual : ∀ β : ℝ, 0 ≤ β →
      dualObjective P X κ u u_max α βStar ≤ dualObjective P X κ u u_max α β) :
    ∫ ω, tLow κ u u_max (X ω) βStar ∂P ≤ 1 - α ∧
      1 - α ≤ ∫ ω, tHigh κ u u_max (X ω) βStar ∂P := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hβStar with rfl | hβ_pos
    · simp_rw [tLow_zero κ hu hmin hmax]
      rw [integral_zero]
      linarith
    · refine le_of_tendsto (tendsto_leftQuot_dualExpectation_nhdsGT P hX κ hu hmin hmax βStar) ?_
      filter_upwards [Ioo_mem_nhdsGT hβ_pos] with h hh
      have hle := hmin_dual (βStar - h) (sub_nonneg.mpr hh.2.le)
      simp only [dualObjective_def] at hle
      rw [div_le_iff₀ hh.1]
      linarith
  · refine ge_of_tendsto (tendsto_rightQuot_dualExpectation_nhdsGT P hX κ hu hmin hmax βStar) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    have hle := hmin_dual (βStar + h) (add_nonneg hβStar hh_pos.le)
    simp only [dualObjective_def] at hle
    rw [le_div_iff₀ hh_pos]
    linarith

end ExpectedOneSidedDerivatives

section SeedMixtureDefs

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Endpoint mixture coverage rule $t^*(x, \xi) := t_{\mathrm{low}}(x, \beta)$ if $\xi \le c$,
else $t_{\mathrm{high}}(x, \beta)$. -/
@[nolint defsWithUnderscore]
noncomputable def seedMixtureRule (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max β : ℝ) (c : unitInterval) (p : 𝒳 × unitInterval) : unitInterval := by
  classical
  exact if p.2 ≤ c then tLowUI κ u u_max p.1 β else tHighUI κ u u_max p.1 β

/-- Definitional equality for `Papers.arxiv_2607_02206.seedMixtureRule`. -/
theorem seedMixtureRule_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max β : ℝ) (c : unitInterval) (p : 𝒳 × unitInterval) :
    seedMixtureRule κ u u_max β c p =
      (by classical exact if p.2 ≤ c then tLowUI κ u u_max p.1 β else tHighUI κ u u_max p.1 β) := by
  rfl

/-- Real coercion of `seedMixtureRule` under `IsProbabilityMeasure (κ x)`. -/
theorem seedMixtureRule_coe (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max β : ℝ} (c : unitInterval) (x : 𝒳) (ξ : unitInterval)
    [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    (seedMixtureRule κ u u_max β c (x, ξ) : ℝ) =
      (by
        classical
        exact if (ξ : ℝ) ≤ (c : ℝ) then tLow κ u u_max x β else tHigh κ u u_max x β) := by
  classical
  rw [seedMixtureRule_def]
  dsimp only
  have hiff : ξ ≤ c ↔ (ξ : ℝ) ≤ (c : ℝ) := Subtype.coe_le_coe.symm
  by_cases h : ξ ≤ c
  · have h' : (ξ : ℝ) ≤ (c : ℝ) := hiff.mp h
    simp only [h, h', ↓reduceIte, tLowUI_coe κ hu hmin hmax]
  · have h' : ¬ ((ξ : ℝ) ≤ (c : ℝ)) := fun hc ↦ h (hiff.mpr hc)
    simp only [h, h', ↓reduceIte, tHighUI_coe κ hu hmin hmax]

/-- Pointwise Lagrangian optimality of `seedMixtureRule`: for every `(x, ξ)`,
`(seedMixtureRule κ u u_max β c (x, ξ) : ℝ) ∈ maximizerSet κ u u_max x β`. -/
theorem seedMixtureRule_mem_maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max β : ℝ} (c : unitInterval) (x : 𝒳) (ξ : unitInterval)
    [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    (seedMixtureRule κ u u_max β c (x, ξ) : ℝ) ∈ maximizerSet κ u u_max x β := by
  classical
  rw [seedMixtureRule_coe κ c x ξ hu hmin hmax]
  split_ifs
  · exact tLow_mem_maximizerSet κ hu hmin hmax
  · exact tHigh_mem_maximizerSet κ hu hmin hmax

end SeedMixtureDefs

section SeedMixtureAndRandomizedOptimality

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Joint Borel measurability of `seedMixtureRule κ u u_max β c`. -/
theorem measurable_seedMixtureRule (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) (c : unitInterval) :
    Measurable (seedMixtureRule κ u u_max β c) := by
  classical
  have hset : MeasurableSet {p : 𝒳 × unitInterval | p.2 ≤ c} :=
    measurableSet_le measurable_snd measurable_const
  have heq : seedMixtureRule κ u u_max β c =
      fun p : 𝒳 × unitInterval ↦
        if p.2 ≤ c then tLowUI κ u u_max p.1 β else tHighUI κ u u_max p.1 β :=
    funext fun p ↦ seedMixtureRule_def κ u u_max β c p
  rw [heq]
  exact Measurable.ite hset
    ((measurable_tLowUI κ hu hmin hmax β).comp measurable_fst)
    ((measurable_tHighUI κ hu hmin hmax β).comp measurable_fst)

private lemma integral_indicator_Iic_uniform {P : Measure Ω} {Ξ : Ω → unitInterval}
    (hΞ_law : HasLaw Ξ (volume : Measure unitInterval) P) (c : unitInterval) :
    ∫ ω, (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) (Ξ ω) ∂P = (c : ℝ) := by
  have hmeas : Measurable ((Set.Iic c).indicator (fun _ : unitInterval ↦ (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Iic
  calc ∫ ω, (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) (Ξ ω) ∂P
      = ∫ ξ, (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) ξ ∂(P.map Ξ) :=
          (integral_map hΞ_law.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ ξ, (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) ξ ∂(volume : Measure unitInterval) := by
          rw [hΞ_law.map_eq]
    _ = (volume : Measure unitInterval).real (Set.Iic c) :=
          integral_indicator_one measurableSet_Iic
    _ = (c : ℝ) := by
          rw [measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal c.2.1]

private lemma integral_indicator_Ioi_uniform {P : Measure Ω} {Ξ : Ω → unitInterval}
    (hΞ_law : HasLaw Ξ (volume : Measure unitInterval) P) (c : unitInterval) :
    ∫ ω, (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) (Ξ ω) ∂P = 1 - (c : ℝ) := by
  have hmeas : Measurable ((Set.Ioi c).indicator (fun _ : unitInterval ↦ (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Ioi
  calc ∫ ω, (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) (Ξ ω) ∂P
      = ∫ ξ, (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) ξ ∂(P.map Ξ) :=
          (integral_map hΞ_law.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ ξ, (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) ξ ∂(volume : Measure unitInterval) := by
          rw [hΞ_law.map_eq]
    _ = (volume : Measure unitInterval).real (Set.Ioi c) :=
          integral_indicator_one measurableSet_Ioi
    _ = 1 - (c : ℝ) := by
          rw [measureReal_def, unitInterval.volume_Ioi,
            ENNReal.toReal_ofReal (sub_nonneg.mpr c.2.2)]

/-- Exact expectation formula for `seedMixtureRule` when `Ξ ~ Unif(0, 1)` is independent of `X`. -/
theorem integral_seedMixtureRule {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Ξ : Ω → unitInterval} (hX : Measurable X)
    (hΞ_law : HasLaw Ξ (volume : Measure unitInterval) P) (hIndep : IndepFun X Ξ P)
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (β : ℝ) (c : unitInterval) :
    ∫ ω, (seedMixtureRule κ u u_max β c (X ω, Ξ ω) : ℝ) ∂P =
      (c : ℝ) * (∫ ω, tLow κ u u_max (X ω) β ∂P) +
        (1 - (c : ℝ)) * (∫ ω, tHigh κ u u_max (X ω) β ∂P) := by
  let g₁ : unitInterval → ℝ := (Set.Iic c).indicator fun _ ↦ (1 : ℝ)
  let g₂ : unitInterval → ℝ := (Set.Ioi c).indicator fun _ ↦ (1 : ℝ)
  have hg₁_meas : Measurable g₁ := measurable_const.indicator measurableSet_Iic
  have hg₂_meas : Measurable g₂ := measurable_const.indicator measurableSet_Ioi
  have hdecomp : ∀ ω, (seedMixtureRule κ u u_max β c (X ω, Ξ ω) : ℝ) =
      tLow κ u u_max (X ω) β * g₁ (Ξ ω) + tHigh κ u u_max (X ω) β * g₂ (Ξ ω) := by
    intro ω
    classical
    rw [seedMixtureRule_coe κ c (X ω) (Ξ ω) hu hmin hmax]
    dsimp only [g₁, g₂]
    by_cases hle : Ξ ω ≤ c
    · have hle' : (Ξ ω : ℝ) ≤ (c : ℝ) := Subtype.coe_le_coe.mpr hle
      have hmem₁ : Ξ ω ∈ Set.Iic c := hle
      have hnlt : Ξ ω ∉ Set.Ioi c := not_lt_of_ge hle
      simp only [hle', ↓reduceIte, Set.indicator_of_mem hmem₁, Set.indicator_of_notMem hnlt]
      ring
    · have hle' : ¬ ((Ξ ω : ℝ) ≤ (c : ℝ)) := fun hc ↦ hle (Subtype.coe_le_coe.mp hc)
      have hnmem₁ : Ξ ω ∉ Set.Iic c := hle
      have hgt : Ξ ω ∈ Set.Ioi c := lt_of_not_ge hle
      simp only [hle', ↓reduceIte, Set.indicator_of_notMem hnmem₁, Set.indicator_of_mem hgt]
      ring
  have hlo_meas : Measurable fun ω ↦ tLow κ u u_max (X ω) β :=
    (measurable_tLow κ hu hmin hmax β).comp hX
  have hhi_meas : Measurable fun ω ↦ tHigh κ u u_max (X ω) β :=
    (measurable_tHigh κ hu hmin hmax β).comp hX
  have hterm₁_int : Integrable (fun ω ↦ tLow κ u u_max (X ω) β * g₁ (Ξ ω)) P := by
    refine Integrable.of_mem_Icc 0 1
      (hlo_meas.aemeasurable.mul (hg₁_meas.comp_aemeasurable hΞ_law.aemeasurable))
      (ae_of_all P fun ω ↦ ?_)
    have hlo := tLow_mem_Icc κ hu hmin hmax (x := X ω) (β := β)
    by_cases h : Ξ ω ∈ Set.Iic c <;> simp [g₁, h, hlo.1, hlo.2]
  have hterm₂_int : Integrable (fun ω ↦ tHigh κ u u_max (X ω) β * g₂ (Ξ ω)) P := by
    refine Integrable.of_mem_Icc 0 1
      (hhi_meas.aemeasurable.mul (hg₂_meas.comp_aemeasurable hΞ_law.aemeasurable))
      (ae_of_all P fun ω ↦ ?_)
    have hhi := tHigh_mem_Icc κ hu hmin hmax (x := X ω) (β := β)
    by_cases h : Ξ ω ∈ Set.Ioi c <;> simp [g₂, h, hhi.1, hhi.2]
  simp_rw [hdecomp]
  rw [integral_add hterm₁_int hterm₂_int]
  have hind₁ : IndepFun (fun ω ↦ tLow κ u u_max (X ω) β) (fun ω ↦ g₁ (Ξ ω)) P :=
    hIndep.comp (measurable_tLow κ hu hmin hmax β) hg₁_meas
  have hind₂ : IndepFun (fun ω ↦ tHigh κ u u_max (X ω) β) (fun ω ↦ g₂ (Ξ ω)) P :=
    hIndep.comp (measurable_tHigh κ hu hmin hmax β) hg₂_meas
  rw [hind₁.integral_fun_mul_eq_mul_integral hlo_meas.aestronglyMeasurable
      (hg₁_meas.comp_aemeasurable hΞ_law.aemeasurable).aestronglyMeasurable,
    hind₂.integral_fun_mul_eq_mul_integral hhi_meas.aestronglyMeasurable
      (hg₂_meas.comp_aemeasurable hΞ_law.aemeasurable).aestronglyMeasurable,
    integral_indicator_Iic_uniform hΞ_law c,
    integral_indicator_Ioi_uniform hΞ_law c]
  ring

/-- Lagrangian identity along any measurable randomized rule `t` taking values in `maximizerSet`:
`∫ ω, theta κ u u_max (X ω) (t (X ω, Ξ ω)) ∂P = dualExpectation P X κ u u_max β - β * ∫ t`. -/
theorem integral_theta_eq_of_mem_maximizerSet {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Ξ : Ω → unitInterval} (hX : Measurable X) (hΞ : Measurable Ξ)
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {β : ℝ} {t : 𝒳 × unitInterval → unitInterval} (ht : Measurable t)
    (hmem : ∀ᵐ ω ∂P, (t (X ω, Ξ ω) : ℝ) ∈ maximizerSet κ u u_max (X ω) β) :
    ∫ ω, theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) ∂P =
      dualExpectation P X κ u u_max β - β * ∫ ω, (t (X ω, Ξ ω) : ℝ) ∂P := by
  have hθ_int := integrable_theta_comp_rand P hX hΞ κ hu hmin hmax ht
  have ht_int : Integrable (fun ω ↦ (t (X ω, Ξ ω) : ℝ)) P :=
    Integrable.of_mem_Icc 0 1
      (measurable_subtype_coe.comp (ht.comp (hX.prodMk hΞ))).aemeasurable
      (ae_of_all P fun ω ↦ (t (X ω, Ξ ω)).2)
  have hae : (fun ω ↦ theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) + β * (t (X ω, Ξ ω) : ℝ)) =ᵐ[P]
      fun ω ↦ mBeta κ u u_max β (X ω) :=
    hmem.mono fun ω hω ↦ ((mem_maximizerSet_iff κ u u_max (X ω) β _).mp hω).2
  have hsum := integral_congr_ae hae
  rw [integral_add hθ_int (ht_int.const_mul β), integral_const_mul, ← dualExpectation_def] at hsum
  linarith

/-- Randomized primal-dual solution of `RA-CPO-2'-Rand`: for `α ∈ (0, 1)` and independent
`Ξ ~ Unif(0, 1)`, there exist `β* ≥ 0` and `c ∈ [0, 1]` such that `seedMixtureRule κ u u_max β* c`
is optimal for `RA-CPO-2'-Rand`, satisfies exact binding coverage `1 - α`, and attains
`dualObjective P X κ u u_max α β*`. -/
theorem exists_seedMixture_optimal_raCPO2'Rand {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Ξ : Ω → unitInterval} (hX : Measurable X) (hΞ_meas : Measurable Ξ)
    (hΞ_law : HasLaw Ξ (volume : Measure unitInterval) P) (hIndep : IndepFun X Ξ P)
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ (βStar : ℝ) (c : unitInterval),
      0 ≤ βStar ∧
      (∀ β : ℝ, 0 ≤ β →
        dualObjective P X κ u u_max α βStar ≤ dualObjective P X κ u u_max α β) ∧
      ∫ ω, (seedMixtureRule κ u u_max βStar c (X ω, Ξ ω) : ℝ) ∂P = 1 - α ∧
      ∫ ω, theta κ u u_max (X ω) (seedMixtureRule κ u u_max βStar c (X ω, Ξ ω) : ℝ) ∂P =
        dualObjective P X κ u u_max α βStar ∧
      ∀ t : 𝒳 × unitInterval → unitInterval, Measurable t →
        1 - α ≤ ∫ ω, (t (X ω, Ξ ω) : ℝ) ∂P →
        ∫ ω, theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) ∂P ≤
          ∫ ω, theta κ u u_max (X ω) (seedMixtureRule κ u u_max βStar c (X ω, Ξ ω) : ℝ) ∂P := by
  obtain ⟨βStar, hβStar, hmin_dual⟩ := exists_dual_minimizer P hX κ hu hmin hmax hα₀
  obtain ⟨hlo_le, hle_hi⟩ :=
    one_sub_alpha_mem_Icc_at_dual_minimizer P hX κ hu hmin hmax hα₁.le hβStar hmin_dual
  set aLo := ∫ ω, tLow κ u u_max (X ω) βStar ∂P
  set aHi := ∫ ω, tHigh κ u u_max (X ω) βStar ∂P
  have ha_le : aLo ≤ aHi := hlo_le.trans hle_hi
  have hc_exists : ∃ c : unitInterval, (c : ℝ) * aLo + (1 - (c : ℝ)) * aHi = 1 - α := by
    rcases eq_or_lt_of_le ha_le with heq | hlt
    · refine ⟨0, ?_⟩
      have ha_eq : aHi = 1 - α := le_antisymm (heq ▸ hlo_le) hle_hi
      simp [ha_eq]
    · have hnum_nonneg : 0 ≤ aHi - (1 - α) := sub_nonneg.mpr hle_hi
      have hden_pos : 0 < aHi - aLo := sub_pos.mpr hlt
      have hnum_le : aHi - (1 - α) ≤ aHi - aLo := sub_le_sub_left hlo_le aHi
      let cVal : ℝ := (aHi - (1 - α)) / (aHi - aLo)
      have hc₀ : 0 ≤ cVal := div_nonneg hnum_nonneg hden_pos.le
      have hc₁ : cVal ≤ 1 := (div_le_one hden_pos).mpr hnum_le
      refine ⟨⟨cVal, ⟨hc₀, hc₁⟩⟩, ?_⟩
      change cVal * aLo + (1 - cVal) * aHi = 1 - α
      have hne : aHi - aLo ≠ 0 := hden_pos.ne'
      dsimp only [cVal]
      field_simp [hne]
      ring
  obtain ⟨c, hc_eq⟩ := hc_exists
  have htStar_meas := measurable_seedMixtureRule κ hu hmin hmax βStar c
  have hint_tStar : ∫ ω, (seedMixtureRule κ u u_max βStar c (X ω, Ξ ω) : ℝ) ∂P = 1 - α := by
    rw [integral_seedMixtureRule hX hΞ_law hIndep κ hu hmin hmax βStar c]
    exact hc_eq
  have hint_theta :
      ∫ ω, theta κ u u_max (X ω) (seedMixtureRule κ u u_max βStar c (X ω, Ξ ω) : ℝ) ∂P =
        dualObjective P X κ u u_max α βStar := by
    rw [integral_theta_eq_of_mem_maximizerSet hX hΞ_meas κ hu hmin hmax htStar_meas
        (ae_of_all P fun ω ↦ seedMixtureRule_mem_maximizerSet κ c (X ω) (Ξ ω) hu hmin hmax),
      hint_tStar, ← dualObjective_def]
  refine ⟨βStar, c, hβStar, hmin_dual, hint_tStar, hint_theta, fun t ht hcov ↦ ?_⟩
  rw [hint_theta]
  exact weak_duality_raCPO2'Rand hX hΞ_meas κ hu hmin hmax hβStar ht hcov

/-- Randomized prediction-set and policy-certificate optimality induced by `seedMixtureRule`:
on a standard Borel outcome space `𝒴`, the threshold prediction sets induced by `seedMixtureRule`
at `κ = condDistrib Y X P` are optimal for `RA-CPO-2-Rand` and `RA-CPO-1-Rand`, and their induced
`(piRARand, nuRARand)` pair is optimal for `RA-DPO-Rand`. -/
theorem exists_seedMixture_optimal_raCPO_rand [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval}
    (hX : Measurable X) (hY : ∀ a, Measurable fun ω ↦ Y ω a) (hΞ_meas : Measurable Ξ)
    (hΞ_law : HasLaw Ξ (volume : Measure unitInterval) P)
    (hIndep : IndepFun (fun ω ↦ (X ω, Y ω)) Ξ P)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let κ := condDistrib Y X P
    ∃ (βStar : ℝ) (c : unitInterval),
      0 ≤ βStar ∧
      ∫ ω, (seedMixtureRule κ u u_max βStar c (X ω, Ξ ω) : ℝ) ∂P = 1 - α ∧
      let CStar : 𝒳 → 𝒜 → unitInterval → Set 𝒴 :=
        fun x a ξ ↦ optimalThresholdSet κ u u_max
          (seedMixtureRule κ u u_max βStar c (x, ξ) : ℝ) x a
      IsOptimalRACPO2Rand u u_max X Y Ξ P α CStar ∧
      IsOptimalRACPO1Rand u u_max X Y Ξ P α CStar ∧
      IsOptimalRADPORand u u_max X Y Ξ P α (piRARand u u_max CStar) (nuRARand u u_max CStar) := by
  intro κ
  have hY_meas : Measurable Y := measurable_pi_iff.mpr hY
  have hX_indep : IndepFun X Ξ P := hIndep.comp measurable_fst measurable_id
  obtain ⟨βStar, c, hβStar, _, hint_tStar, _, ht_opt⟩ :=
    exists_seedMixture_optimal_raCPO2'Rand hX hΞ_meas hΞ_law hX_indep κ hu hmin hmax hα₀ hα₁
  have hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ :=
    (compProd_map_condDistrib hX.aemeasurable hY_meas.aemeasurable).symm
  have htStar_meas := measurable_seedMixtureRule κ hu hmin hmax βStar c
  obtain ⟨hC_joint, hC_inf, hC_univ_prod, hC_max⟩ :=
    optimalThresholdSet_isOptimal_raCPO2Rand hX hY_meas hΞ_meas hκ hIndep hu hmin hmax
      htStar_meas hint_tStar.symm.le ht_opt
  let CStar : 𝒳 → 𝒜 → unitInterval → Set 𝒴 :=
    fun x a ξ ↦ optimalThresholdSet κ u u_max (seedMixtureRule κ u u_max βStar c (x, ξ) : ℝ) x a
  have hCStar_feas2 : IsFeasibleRACPO2Rand u u_max X Y Ξ P α CStar := by
    rw [isFeasibleRACPO2Rand_def, isMeasurableRandPredSet_def, hasUniversalRandPolicyCoverage_def]
    refine ⟨⟨hC_joint, hC_inf⟩, fun π hπ ↦ ?_⟩
    rw [hasRandPolicyCoverage_def]
    rw [hasUniversalPolicyCoverage_def] at hC_univ_prod
    exact (hasPolicyCoverage_def _ _ _ _ _ _).mp (hC_univ_prod (Function.uncurry π) hπ)
  have hCStar_opt2 : IsOptimalRACPO2Rand u u_max X Y Ξ P α CStar := by
    rw [isOptimalRACPO2Rand_def]
    refine ⟨hCStar_feas2, le_antisymm (le_optRACPO2Rand_of_feasible hCStar_feas2) ?_⟩
    rw [optRACPO2Rand_def]
    refine sSup_le ?_
    rintro _ ⟨C, hC_feas, rfl⟩
    simp only [mem_ofPred_eq] at hC_feas
    rw [isFeasibleRACPO2Rand_def, isMeasurableRandPredSet_def,
      hasUniversalRandPolicyCoverage_def] at hC_feas
    have hC_univ' : HasUniversalPolicyCoverage (fun ω ↦ (X ω, Ξ ω)) Y
        (fun p a ↦ C p.1 a p.2) P α := by
      rw [hasUniversalPolicyCoverage_def]
      intro π' hπ'
      rw [hasPolicyCoverage_def]
      exact (hasRandPolicyCoverage_def _ _ _ _ _ _ _).mp
        (hC_feas.2 (Function.curry π') (by simpa using hπ'))
    exact EReal.coe_le_coe_iff.mpr (hC_max C hC_feas.1.1 hC_feas.1.2 hC_univ')
  have hCStar_opt1 : IsOptimalRACPO1Rand u u_max X Y Ξ P α CStar :=
    optimalRACPO1Rand_of_optimalRACPO2Rand hmin hmax hX hY hΞ_law hIndep.symm hCStar_opt2
  have hDPO_opt :
      IsOptimalRADPORand u u_max X Y Ξ P α (piRARand u u_max CStar) (nuRARand u u_max CStar) :=
    optimalRADPORand_of_optimalRACPO2Rand hu hmin hmax hX hY hΞ_law hIndep.symm hCStar_opt2
  exact ⟨βStar, c, hβStar, hint_tStar, hCStar_opt2, hCStar_opt1, hDPO_opt⟩

end SeedMixtureAndRandomizedOptimality

section DeterministicGOptDefs

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Canonical deterministic conditional coverage allocation rule
$g(x, \beta) := \sup S(x, \beta)$ (which equals the unique maximizer of
$s \mapsto \theta(x, s) + \beta s$ on $[0, 1]$ whenever $S(x, \beta)$ is a subsingleton). -/
@[nolint defsWithUnderscore]
noncomputable def gOpt (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) : ℝ :=
  tHigh κ u u_max x β

/-- Definitional equality for `Papers.arxiv_2607_02206.gOpt`. -/
theorem gOpt_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) :
    gOpt κ u u_max x β = tHigh κ u u_max x β := by
  rfl

/-- Canonical `unitInterval`-valued version of `gOpt`. -/
@[nolint defsWithUnderscore]
noncomputable def gOptUI (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) : unitInterval :=
  tHighUI κ u u_max x β

/-- Definitional equality for `Papers.arxiv_2607_02206.gOptUI`. -/
theorem gOptUI_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) :
    gOptUI κ u u_max x β = tHighUI κ u u_max x β := by
  rfl

/-- Real coercion of `gOptUI` under `IsProbabilityMeasure (κ x)`. -/
theorem gOptUI_coe (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    (gOptUI κ u u_max x β : ℝ) = gOpt κ u u_max x β := by
  rw [gOptUI_def, gOpt_def, tHighUI_coe κ hu hmin hmax]

end DeterministicGOptDefs

section DeterministicOptimalPredictionSets

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Deterministic primal-dual solution of `RA-CPO-2'` under almost-sure uniqueness of the
maximizer of $s \mapsto \theta(x, s) + \beta s$: for `α ∈ (0, 1)`, there exists `β* ≥ 0` such that
`t*(x) = gOptUI κ u u_max x β*` satisfies `∫ ω, gOpt κ u u_max (X ω) β* ∂P = 1 - α`, attains
`dualObjective P X κ u u_max α β*`, and is optimal for `RA-CPO-2'`. -/
theorem exists_deterministic_optimal_raCPO2' {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (huniq : ∀ β : ℝ, 0 ≤ β → ∀ᵐ x ∂(P.map X), (maximizerSet κ u u_max x β).Subsingleton) :
    ∃ βStar : ℝ,
      0 ≤ βStar ∧
      ∫ ω, gOpt κ u u_max (X ω) βStar ∂P = 1 - α ∧
      ∫ ω, theta κ u u_max (X ω) (gOpt κ u u_max (X ω) βStar) ∂P =
        dualObjective P X κ u u_max α βStar ∧
      ∀ t : 𝒳 → unitInterval, Measurable t →
        1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P →
        ∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P ≤
          ∫ ω, theta κ u u_max (X ω) (gOpt κ u u_max (X ω) βStar) ∂P := by
  obtain ⟨βStar, hβStar, hmin_dual⟩ := exists_dual_minimizer P hX κ hu hmin hmax hα₀
  obtain ⟨hlo_le, hle_hi⟩ :=
    one_sub_alpha_mem_Icc_at_dual_minimizer P hX κ hu hmin hmax hα₁.le hβStar hmin_dual
  have hsub_ae : ∀ᵐ ω ∂P, (maximizerSet κ u u_max (X ω) βStar).Subsingleton := by
    have hset : MeasurableSet {x : 𝒳 | (maximizerSet κ u u_max x βStar).Subsingleton} := by
      have heq_set : {x : 𝒳 | (maximizerSet κ u u_max x βStar).Subsingleton} =
          {x : 𝒳 | tLow κ u u_max x βStar = tHigh κ u u_max x βStar} := by
        ext x
        simp only [mem_ofPred_eq]
        refine ⟨tLow_eq_tHigh_of_subsingleton κ hu hmin hmax, fun heq s₁ hs₁ s₂ hs₂ ↦ ?_⟩
        have h₁ := tLow_le_of_mem_maximizerSet κ hu hmin hmax hs₁
        have h₁' := le_tHigh_of_mem_maximizerSet κ hu hmin hmax hs₁
        have h₂ := tLow_le_of_mem_maximizerSet κ hu hmin hmax hs₂
        have h₂' := le_tHigh_of_mem_maximizerSet κ hu hmin hmax hs₂
        linarith
      rw [heq_set]
      exact measurableSet_eq_fun (measurable_tLow κ hu hmin hmax βStar)
        (measurable_tHigh κ hu hmin hmax βStar)
    exact (ae_map_iff hX.aemeasurable hset).mp (huniq βStar hβStar)
  have htLow_eq_ae :
      (fun ω ↦ tLow κ u u_max (X ω) βStar) =ᵐ[P] fun ω ↦ tHigh κ u u_max (X ω) βStar :=
    hsub_ae.mono fun _ hsub ↦ tLow_eq_tHigh_of_subsingleton κ hu hmin hmax hsub
  have hint_eq : ∫ ω, tLow κ u u_max (X ω) βStar ∂P = ∫ ω, tHigh κ u u_max (X ω) βStar ∂P :=
    integral_congr_ae htLow_eq_ae
  have hint_g : ∫ ω, gOpt κ u u_max (X ω) βStar ∂P = 1 - α := by
    simp_rw [gOpt_def]
    exact le_antisymm (hint_eq ▸ hlo_le) hle_hi
  let tStar : 𝒳 → unitInterval := fun x ↦ gOptUI κ u u_max x βStar
  have htStar_meas : Measurable tStar := measurable_tHighUI κ hu hmin hmax βStar
  have hθ_int := integrable_theta_comp_det P hX κ hu hmin hmax htStar_meas
  have hg_int : Integrable (fun ω ↦ gOpt κ u u_max (X ω) βStar) P :=
    integrable_tHigh P hX κ hu hmin hmax βStar
  have hθ_coe : (fun ω ↦ theta κ u u_max (X ω) (gOpt κ u u_max (X ω) βStar)) =
      fun ω ↦ theta κ u u_max (X ω) (tStar (X ω) : ℝ) := by
    ext ω
    simp [tStar, gOptUI_coe κ hu hmin hmax]
  have hint_theta :
      ∫ ω, theta κ u u_max (X ω) (gOpt κ u u_max (X ω) βStar) ∂P =
        dualObjective P X κ u u_max α βStar := by
    have hae : (fun ω ↦ theta κ u u_max (X ω) (gOpt κ u u_max (X ω) βStar) +
        βStar * gOpt κ u u_max (X ω) βStar) =ᵐ[P] fun ω ↦ mBeta κ u u_max βStar (X ω) :=
      ae_of_all P fun ω ↦
        ((mem_maximizerSet_iff κ u u_max (X ω) βStar _).mp
          (tHigh_mem_maximizerSet κ hu hmin hmax (x := X ω) (β := βStar))).2
    have hθ_int' : Integrable (fun ω ↦ theta κ u u_max (X ω) (gOpt κ u u_max (X ω) βStar)) P := by
      rwa [hθ_coe]
    have hsum := integral_congr_ae hae
    rw [integral_add hθ_int' (hg_int.const_mul βStar), integral_const_mul, hint_g,
      ← dualExpectation_def] at hsum
    rw [dualObjective_def]
    linarith
  refine ⟨βStar, hβStar, hint_g, hint_theta, fun t ht hcov ↦ ?_⟩
  rw [hint_theta]
  exact weak_duality_raCPO2' hX κ hu hmin hmax hβStar ht hcov

/-- Explicit optimal deterministic prediction sets under almost-sure uniqueness of the pointwise
Lagrangian maximizer: at `κ = condDistrib Y X P`, there exists `β* ≥ 0` such that
`C*(x, a) = optimalThresholdSet κ u u_max (gOpt κ u u_max x β*) x a` is optimal for `RA-CPO-2` and
`RA-CPO-1`, `(piRA u u_max C*, nuRA u u_max C*)` is optimal for `RA-DPO`, and pointwise
`infUtility`, `piRA`, and `nuRA` coincide with `gamma`, `optAction`, and `theta` evaluated at
`gOpt κ u u_max x β*`. -/
theorem exists_deterministic_optimal_raCPO [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} (hX : Measurable X) (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (huniq : ∀ β : ℝ, 0 ≤ β →
      ∀ᵐ x ∂(P.map X), (maximizerSet (condDistrib Y X P) u u_max x β).Subsingleton) :
    let κ := condDistrib Y X P
    ∃ βStar : ℝ,
      0 ≤ βStar ∧
      ∫ ω, gOpt κ u u_max (X ω) βStar ∂P = 1 - α ∧
      let CStar : 𝒳 → 𝒜 → Set 𝒴 :=
        fun x a ↦ optimalThresholdSet κ u u_max (gOpt κ u u_max x βStar) x a
      IsOptimalRACPO2 u u_max X Y P α CStar ∧
      IsOptimalRACPO1 u u_max X Y P α CStar ∧
      IsOptimalRADPO u u_max X Y P α (piRA u u_max CStar) (nuRA u u_max CStar) ∧
      (∀ x a, infUtility u u_max (CStar x a) a =
        gamma κ u u_max x (gOpt κ u u_max x βStar) a) ∧
      (∀ x, piRA u u_max CStar x = optAction κ u u_max x (gOpt κ u u_max x βStar)) ∧
      (∀ x, nuRA u u_max CStar x = theta κ u u_max x (gOpt κ u u_max x βStar)) := by
  intro κ
  have hY_meas : Measurable Y := measurable_pi_iff.mpr hY
  obtain ⟨βStar, hβStar, hint_g, _, ht_opt⟩ :=
    exists_deterministic_optimal_raCPO2' hX κ hu hmin hmax hα₀ hα₁ huniq
  let tStar : 𝒳 → unitInterval := fun x ↦ gOptUI κ u u_max x βStar
  have htStar_meas : Measurable tStar := measurable_tHighUI κ hu hmin hmax βStar
  have htStar_cov : 1 - α ≤ ∫ ω, (tStar (X ω) : ℝ) ∂P := by
    have hcoe : (fun ω ↦ (tStar (X ω) : ℝ)) = fun ω ↦ gOpt κ u u_max (X ω) βStar := by
      ext ω; exact gOptUI_coe κ hu hmin hmax
    rw [hcoe, hint_g]
  have htStar_opt : ∀ t : 𝒳 → unitInterval, Measurable t →
      1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P →
      ∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P ≤
        ∫ ω, theta κ u u_max (X ω) (tStar (X ω) : ℝ) ∂P := by
    intro t ht hcov
    have hcoe : (fun ω ↦ theta κ u u_max (X ω) (tStar (X ω) : ℝ)) =
        fun ω ↦ theta κ u u_max (X ω) (gOpt κ u u_max (X ω) βStar) := by
      ext ω; simp [tStar, gOptUI_coe κ hu hmin hmax]
    rw [hcoe]
    exact ht_opt t ht hcov
  have hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ :=
    (compProd_map_condDistrib hX.aemeasurable hY_meas.aemeasurable).symm
  obtain ⟨hC_joint, hC_inf, hC_univ, hC_max⟩ :=
    optimalThresholdSet_isOptimal_raCPO2 hX hY_meas hκ hu hmin hmax htStar_meas htStar_cov
      htStar_opt
  let CStar : 𝒳 → 𝒜 → Set 𝒴 :=
    fun x a ↦ optimalThresholdSet κ u u_max (gOpt κ u u_max x βStar) x a
  have hCStar_eq : CStar = fun x a ↦ optimalThresholdSet κ u u_max (tStar x : ℝ) x a := by
    ext x a y
    simp [CStar, tStar, gOptUI_coe κ hu hmin hmax]
  have hCStar_feas2 : IsFeasibleRACPO2 u u_max X Y P α CStar := by
    rw [hCStar_eq, isFeasibleRACPO2_def, isMeasurablePredSet_def]
    exact ⟨⟨hC_joint, hC_inf⟩, hC_univ⟩
  have hCStar_opt2 : IsOptimalRACPO2 u u_max X Y P α CStar := by
    rw [isOptimalRACPO2_def]
    refine ⟨hCStar_feas2, le_antisymm (le_optRACPO2_of_feasible hCStar_feas2) ?_⟩
    rw [optRACPO2_def]
    refine sSup_le ?_
    rintro _ ⟨C, hC_feas, rfl⟩
    simp only [mem_ofPred_eq] at hC_feas
    rw [isFeasibleRACPO2_def, isMeasurablePredSet_def] at hC_feas
    rw [hCStar_eq]
    exact EReal.coe_le_coe_iff.mpr (hC_max C hC_feas.1.1 hC_feas.1.2 hC_feas.2)
  have hCStar_opt1 : IsOptimalRACPO1 u u_max X Y P α CStar :=
    optimalRACPO1_of_optimalRACPO2 hmin hmax hX hY hCStar_opt2
  have hDPO_opt : IsOptimalRADPO u u_max X Y P α (piRA u u_max CStar) (nuRA u u_max CStar) :=
    optimalRADPO_of_optimalRACPO2 hu hmin hmax hX hY hCStar_opt2
  have hinf_eq : ∀ x a, infUtility u u_max (CStar x a) a =
      gamma κ u u_max x (gOpt κ u u_max x βStar) a := fun x a ↦
    infUtility_optimalThresholdSet κ a (hu a) (hmin a) (hmax a)
      (tHigh_mem_Icc κ hu hmin hmax)
  have hpi_eq : ∀ x, piRA u u_max CStar x =
      optAction κ u u_max x (gOpt κ u u_max x βStar) := fun x ↦ by
    rw [piRA_def, optAction_def]
    congr 1; ext a
    exact hinf_eq x a
  have hnu_eq : ∀ x, nuRA u u_max CStar x =
      theta κ u u_max x (gOpt κ u u_max x βStar) := fun x ↦ by
    rw [nuRA_def]
    simpa only [CStar, hinf_eq x] using (theta_def κ u u_max x (gOpt κ u u_max x βStar)).symm
  exact ⟨βStar, hβStar, hint_g, hCStar_opt2, hCStar_opt1, hDPO_opt, hinf_eq, hpi_eq, hnu_eq⟩

end DeterministicOptimalPredictionSets

end Papers.arxiv_2607_02206
