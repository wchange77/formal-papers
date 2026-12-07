/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Markou, "A simple consensus model
   for an increasing population of agents with i.i.d incoming opinions", arXiv:2311.11774,
   https://arxiv.org/abs/2311.11774, DOI: https://doi.org/10.1016/j.spl.2024.110345. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11774.Moments

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Empirical Variance Dynamics, Jump Estimates, and Proposition 2

Pathwise calculus, arrival jump formula, expectation estimates, dominated-convergence regularity,
and differential/jump bounds for the expected empirical opinion variance
$\mathbb{E}[\mathcal{V}(\{x(s)\})]$ in Section 3.2 of Ioannis Markou, *A simple consensus model
for an increasing population of agents with i.i.d incoming opinions* (`arXiv:2311.11774`),
formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11774.expectedVariance`: expected empirical opinion variance
  $\mathbb{E}[\mathcal{V}(\{x(s)\})]$.
* `Papers.arxiv_2311_11774.coeffC`, `Papers.arxiv_2311_11774.tendsto_coeffC_one`: jump
  variance coefficient $c_k = \frac{(k + 2 N_0)(k - 1)}{(N_0 + k)^2}$ and $c_k \to 1$.
* `Papers.arxiv_2311_11774.hasDerivAt_varianceFunctional`,
  `Papers.arxiv_2311_11774.continuousWithinAt_varianceFunctional_Ici`,
  `Papers.arxiv_2311_11774.tendsto_varianceFunctional_nhdsLT`,
  `Papers.arxiv_2311_11774.leftLimAt_varianceFunctional_eq`,
  `Papers.arxiv_2311_11774.jumpAt_varianceFunctional_eq`: pathwise derivative, one-sided
  limits, and jump formula `\eqref{eq:DeltaV}`.
* `Papers.arxiv_2311_11774.moment1_sub_incoming_eq`,
  `Papers.arxiv_2311_11774.integral_norm_sum_incoming_diff_sq`,
  `Papers.arxiv_2311_11774.integral_inner_initial_sub_incoming_diff`,
  `Papers.arxiv_2311_11774.expectation_moment1_sub_incoming_bounds`,
  `Papers.arxiv_2311_11774.expectation_incoming_sub_prev_moment1_bound`: arrival jump
  expectation estimates `\eqref{eq:m_1-X_k}`–`\eqref{eq:Ineq3}`.
* `Papers.arxiv_2311_11774.continuousWithinAt_expectedVariance_Ici`,
  `Papers.arxiv_2311_11774.tendsto_expectedVariance_nhdsLT`,
  `Papers.arxiv_2311_11774.leftLimAt_expectedVariance_eq`,
  `Papers.arxiv_2311_11774.hasDerivAt_expectedVariance`,
  `Papers.arxiv_2311_11774.deriv_expectedVariance_le_neg_mul`,
  `Papers.arxiv_2311_11774.deriv_expectedVariance_ge_neg_two_mul`,
  `Papers.arxiv_2311_11774.jumpAt_expectedVariance_bounds`,
  `Papers.arxiv_2311_11774.proposition_2`: Proposition 2.

## Source correspondence

Compiled source:
`A_discrete_Opinion_model_for_increasing_population.tex`
(`arXiv:2311.11774`, Section 3.2, lines 151–195):
- , , :
  `expectedVariance`, `coeffC`, `tendsto_coeffC_one`, `deriv_expectedVariance_le_neg_mul`,
  `jumpAt_expectedVariance_bounds`, `proposition_2`.
-  (lines 162–175): `hasDerivAt_varianceFunctional`,
  `continuousWithinAt_varianceFunctional_Ici`, `tendsto_varianceFunctional_nhdsLT`,
  `leftLimAt_varianceFunctional_eq`, `jumpAt_varianceFunctional_eq`.
- – (lines 176–188): `moment1_sub_incoming_eq`,
  `integral_norm_sum_incoming_diff_sq`, `integral_inner_initial_sub_incoming_diff`,
  `expectation_moment1_sub_incoming_bounds`, `expectation_incoming_sub_prev_moment1_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2311_11774

/-! ### 1. Expected Variance and Jump Variance Coefficient -/

section Definitions

variable {d : ℕ}

/-- Expected empirical opinion variance $\mathbb{E}[\mathcal{V}(\{x(s)\})]$ at time $s$. -/
@[expose] noncomputable def expectedVariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N₀ : ℕ) (t : ℕ → ℝ) (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  ∫ ω, varianceFunctional N₀ t x ω s ∂P

/-- Definitional expansion of `expectedVariance`. -/
theorem expectedVariance_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N₀ : ℕ) (t : ℕ → ℝ) (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    expectedVariance P N₀ t x s = ∫ ω, varianceFunctional N₀ t x ω s ∂P :=
  rfl

/-- Nonnegativity of `expectedVariance`. -/
theorem expectedVariance_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N₀ : ℕ) (t : ℕ → ℝ) (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 ≤ expectedVariance P N₀ t x s := by
  rw [expectedVariance_def]
  exact integral_nonneg fun ω ↦ varianceFunctional_nonneg N₀ t x ω s

/-- Jump variance coefficient
$$c_k := \frac{(k + 2 N_0)(k - 1)}{(N_0 + k)^2}$$
(Proposition 2, line 158). -/
@[expose] noncomputable def coeffC (N₀ k : ℕ) : ℝ :=
  (((k : ℝ) + 2 * (N₀ : ℝ)) * ((k : ℝ) - 1)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2)

/-- Definitional expansion of `coeffC`. -/
theorem coeffC_def (N₀ k : ℕ) :
    coeffC N₀ k = (((k : ℝ) + 2 * (N₀ : ℝ)) * ((k : ℝ) - 1)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) :=
  rfl

/-- Nonnegativity of `coeffC N₀ k` for `1 ≤ k`. -/
theorem coeffC_nonneg (N₀ : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ coeffC N₀ k := by
  rw [coeffC_def]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hnum : 0 ≤ ((k : ℝ) + 2 * (N₀ : ℝ)) * ((k : ℝ) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hk1)
  exact div_nonneg hnum (sq_nonneg _)

private lemma coeffC_eq_one_sub {N₀ k : ℕ} (hk : 1 ≤ k) :
    coeffC N₀ k =
      1 - ((k : ℝ) + (N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) := by
  have hden : ((N₀ : ℝ) + (k : ℝ)) ≠ 0 := by positivity
  rw [coeffC_def]
  field_simp [hden]
  ring

/-- Upper bound `coeffC N₀ k ≤ 1` for all `N₀, k`. -/
theorem coeffC_le_one (N₀ k : ℕ) : coeffC N₀ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [coeffC_def]
    simp only [Nat.cast_zero, zero_add, zero_sub, mul_neg, mul_one, add_zero]
    have hneg : -(2 * (N₀ : ℝ)) / ((N₀ : ℝ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
    linarith
  · rw [coeffC_eq_one_sub hk]
    have hrem : 0 ≤ ((k : ℝ) + (N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) :=
      div_nonneg (by positivity) (sq_nonneg _)
    linarith

/-- Asymptotic convergence $c_k \to 1$ as $k \to \infty$ (Proposition 2, line 158). -/
theorem tendsto_coeffC_one (N₀ : ℕ) : Tendsto (coeffC N₀) atTop (𝓝 1) := by
  let rem : ℕ → ℝ :=
    fun k ↦ ((k : ℝ) + (N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2)
  let upper : ℕ → ℝ :=
    fun k ↦ (1 / (k : ℝ)) + ((N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) * (1 / (k : ℝ)) ^ 2
  have hupper_zero : Tendsto upper atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ ↦ ((N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) * (1 / (k : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ))).mul (hinv.pow 2)
    simpa [upper] using hinv.add h2
  have hrem_zero : Tendsto rem atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
      (Eventually.of_forall fun k ↦ by dsimp [rem]; positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hNk_pos : (0 : ℝ) < (N₀ : ℝ) + (k : ℝ) := by positivity
    have hNk_ge : (k : ℝ) ≤ (N₀ : ℝ) + (k : ℝ) := by
      linarith [show (0 : ℝ) ≤ (N₀ : ℝ) by positivity]
    have hsq_ge : (k : ℝ) ^ 2 ≤ ((N₀ : ℝ) + (k : ℝ)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hk_pos, abs_of_pos hNk_pos]; exact hNk_ge)
    have h1 : (k : ℝ) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) ≤ 1 / (k : ℝ) := by
      calc (k : ℝ) / (((N₀ : ℝ) + (k : ℝ)) ^ 2)
          ≤ ((N₀ : ℝ) + (k : ℝ)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_right hNk_ge (sq_nonneg _)
        _ = 1 / ((N₀ : ℝ) + (k : ℝ)) := by field_simp [hNk_pos.ne']
        _ ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hNk_ge
    have h2 : ((N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) ≤
        ((N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) * (1 / (k : ℝ)) ^ 2 := by
      calc ((N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2)
          ≤ ((N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) / ((k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hk_pos) hsq_ge
        _ = ((N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) * (1 / (k : ℝ)) ^ 2 := by
            field_simp [hk_pos.ne']
    dsimp [rem, upper]
    have hsplit :
        ((k : ℝ) + (N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) =
          (k : ℝ) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) +
            ((N₀ : ℝ) ^ 2 + 2 * (N₀ : ℝ)) / (((N₀ : ℝ) + (k : ℝ)) ^ 2) := by ring
    linarith
  have h1_sub : Tendsto (fun k : ℕ ↦ 1 - rem k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hrem_zero
  refine h1_sub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact (coeffC_eq_one_sub hk).symm

end Definitions

/-! ### 2. Pathwise Calculus and Arrival Jump Identity for the Variance Functional -/

section PathwiseVariance

variable {d : ℕ} {Ω : Type*}

/-- Pathwise derivative of the variance functional on interior intervals:
$\dot{\mathcal{V}}(\{x(s)\}) = D(s)$ for $s \in (t_k, t_{k+1})$ (Section 3.2, line 162). -/
theorem hasDerivAt_varianceFunctional {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    HasDerivAt (varianceFunctional N₀ t x ω) (dissipation N₀ t ψ x ω s) s := by
  have heq : varianceFunctional N₀ t x ω =
      fun u ↦ moment2 N₀ t x ω u - ‖moment1 N₀ t x ω u‖ ^ 2 :=
    funext fun u ↦ varianceFunctional_eq_moment2_sub_norm_sq hN₀ t x ω u
  rw [heq]
  have hm1 := hasDerivAt_moment1 ht hx ω k hs
  have hnorm_sq : HasDerivAt (fun u ↦ ‖moment1 N₀ t x ω u‖ ^ 2) 0 s := by
    have hinner := HasDerivAt.inner ℝ hm1 hm1
    simp only [real_inner_self_eq_norm_sq, inner_zero_left, inner_zero_right, add_zero] at hinner
    exact hinner
  have hsub := (hasDerivAt_moment2 hN₀ ht hx ω k hs).sub hnorm_sq
  rwa [sub_zero] at hsub

/-- Right-continuity of `varianceFunctional N₀ t x ω` at `t k` within `[t k, ∞)`. -/
theorem continuousWithinAt_varianceFunctional_Ici {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) :
    ContinuousWithinAt (varianceFunctional N₀ t x ω) (Set.Ici (t k)) (t k) := by
  have heq : varianceFunctional N₀ t x ω =
      fun u ↦ moment2 N₀ t x ω u - ‖moment1 N₀ t x ω u‖ ^ 2 :=
    funext fun u ↦ varianceFunctional_eq_moment2_sub_norm_sq hN₀ t x ω u
  rw [heq]
  exact (continuousWithinAt_moment2_Ici ht hx ω k).sub
    ((continuousWithinAt_moment1_Ici ht hx ω k).norm.pow 2)

/-- Left-hand limit of `varianceFunctional N₀ t x ω` at arrival time `t k` (`k ≥ 1`). -/
theorem tendsto_varianceFunctional_nhdsLT {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (varianceFunctional N₀ t x ω) (𝓝[<] (t k))
      (𝓝 ((moment2 N₀ t x ω (t (k - 1)) +
            ∫ u in (t (k - 1))..(t k), dissipation N₀ t ψ x ω u) -
          ‖moment1 N₀ t x ω (t (k - 1))‖ ^ 2)) := by
  have heq : varianceFunctional N₀ t x ω =
      fun u ↦ moment2 N₀ t x ω u - ‖moment1 N₀ t x ω u‖ ^ 2 :=
    funext fun u ↦ varianceFunctional_eq_moment2_sub_norm_sq hN₀ t x ω u
  rw [heq]
  exact (tendsto_moment2_nhdsLT hN₀ ht hψ hx ω hk).sub
    ((tendsto_moment1_nhdsLT ht hx ω hk).norm.pow 2)

/-- Explicit value of `ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k)` for `k ≥ 1`. -/
theorem leftLimAt_varianceFunctional_eq {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} (hk : 1 ≤ k) :
    ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k) =
      (moment2 N₀ t x ω (t (k - 1)) +
          ∫ u in (t (k - 1))..(t k), dissipation N₀ t ψ x ω u) -
        ‖moment1 N₀ t x ω (t (k - 1))‖ ^ 2 :=
  ODE.leftLimAt_eq_of_tendsto (tendsto_varianceFunctional_nhdsLT hN₀ ht hψ hx ω hk)

/-- Pathwise jump identity for the empirical variance functional at arrival time `t k` (`k ≥ 1`)
(`\eqref{eq:DeltaV}`, line 174):
$$\Delta_j \mathcal{V}(\{x(t_k)\})
  = \frac{1}{N_0 + k} \|X_k - m_1(t_k)\|^2
  + \frac{N_0 + k - 1}{(N_0 + k)^3} \|X_k - m_1(t_{k-1})\|^2
  - \frac{1}{N_0 + k} \mathcal{V}(\{x(t_k^-)\}).$$ -/
theorem jumpAt_varianceFunctional_eq {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} (hk : 1 ≤ k) :
    ODE.jumpAt (varianceFunctional N₀ t x ω) (t k) =
      (1 / (N₀ + k : ℝ)) * ‖X k ω - moment1 N₀ t x ω (t k)‖ ^ 2 +
        (((N₀ + k - 1 : ℝ)) / ((N₀ + k : ℝ) ^ 3)) *
          ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ^ 2 -
        (1 / (N₀ + k : ℝ)) * ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k) := by
  have hNpos : (0 : ℝ) < (N₀ + k : ℝ) := by positivity
  have hNne : (N₀ + k : ℝ) ≠ 0 := hNpos.ne'
  set N : ℝ := (N₀ + k : ℝ)
  set m_prev : EuclideanSpace ℝ (Fin d) := moment1 N₀ t x ω (t (k - 1))
  set m_curr : EuclideanSpace ℝ (Fin d) := moment1 N₀ t x ω (t k)
  set ΔX : EuclideanSpace ℝ (Fin d) := X k ω - m_prev
  have hm_jump : m_curr = m_prev + (1 / N) • ΔX := by
    have hj := jump_moment1 hN₀ ht hx ω hk
    dsimp [m_curr, m_prev, ΔX, N] at hj ⊢
    rw [← smul_sub] at hj
    calc moment1 N₀ t x ω (t k)
        = (moment1 N₀ t x ω (t k) - moment1 N₀ t x ω (t (k - 1))) +
            moment1 N₀ t x ω (t (k - 1)) := (sub_add_cancel _ _).symm
      _ = moment1 N₀ t x ω (t (k - 1)) +
            (1 / (N₀ + k : ℝ)) • (X k ω - moment1 N₀ t x ω (t (k - 1))) := by
          rw [hj, add_comm]
  have hX_sub_curr : X k ω - m_curr = ((N - 1) / N) • ΔX := by
    have hdiff : X k ω - m_curr = ΔX - (1 / N) • ΔX := by
      dsimp [ΔX]
      rw [hm_jump]
      abel
    rw [hdiff]
    calc ΔX - (1 / N) • ΔX = ((1 : ℝ) - 1 / N) • ΔX := by rw [sub_smul, one_smul]
      _ = ((N - 1) / N) • ΔX := by
          congr 1
          field_simp [hNne]
  have hnorm_X_curr :
      ‖X k ω - m_curr‖ ^ 2 = (((N - 1) ^ 2) / (N ^ 2)) * ‖ΔX‖ ^ 2 := by
    rw [hX_sub_curr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  have hnorm_m_curr :
      ‖m_curr‖ ^ 2 =
        ‖m_prev‖ ^ 2 + (2 / N) * ⟪m_prev, ΔX⟫_ℝ + (1 / (N ^ 2)) * ‖ΔX‖ ^ 2 := by
    rw [hm_jump, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      one_div_pow]
    ring
  have hnorm_X :
      ‖X k ω‖ ^ 2 = ‖m_prev‖ ^ 2 + 2 * ⟪m_prev, ΔX⟫_ℝ + ‖ΔX‖ ^ 2 := by
    have hX_eq : X k ω = m_prev + ΔX := by dsimp [ΔX]; abel
    rw [hX_eq, norm_add_sq_real]
  have hm2_jump :
      moment2 N₀ t x ω (t k) - ODE.leftLimAt (moment2 N₀ t x ω) (t k) =
        (1 / N) * ‖X k ω‖ ^ 2 - (1 / N) * ODE.leftLimAt (moment2 N₀ t x ω) (t k) := by
    rw [← ODE.jumpAt_def]
    exact jumpAt_moment2 hN₀ ht hψ hx ω hk
  have hm2_lim := ODE.leftLimAt_eq_of_tendsto (tendsto_moment2_nhdsLT hN₀ ht hψ hx ω hk)
  have hv_lim := leftLimAt_varianceFunctional_eq hN₀ ht hψ hx ω hk
  have hv_tk := varianceFunctional_eq_moment2_sub_norm_sq hN₀ t x ω (t k)
  rw [ODE.jumpAt_def, hv_tk, hv_lim, ← hm2_lim]
  change (moment2 N₀ t x ω (t k) - ‖m_curr‖ ^ 2) -
      (ODE.leftLimAt (moment2 N₀ t x ω) (t k) - ‖m_prev‖ ^ 2) =
    (1 / N) * ‖X k ω - m_curr‖ ^ 2 + ((N - 1) / (N ^ 3)) * ‖ΔX‖ ^ 2 -
      (1 / N) * (ODE.leftLimAt (moment2 N₀ t x ω) (t k) - ‖m_prev‖ ^ 2)
  rw [hnorm_X_curr, hnorm_m_curr]
  have hm2_tk :
      moment2 N₀ t x ω (t k) =
        (1 / N) * ‖X k ω‖ ^ 2 + (1 - 1 / N) * ODE.leftLimAt (moment2 N₀ t x ω) (t k) := by
    linarith
  rw [hm2_tk, hnorm_X]
  field_simp [hNne]
  ring

end PathwiseVariance

/-! ### 3. Expectation Estimates at Arrival Times -/

section ExpectationEstimates

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrable_norm_sub_sq_incoming {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {i : ℕ} (hi : 1 ≤ i) :
    Integrable (fun ω ↦ ‖X i ω - m‖ ^ 2) P := by
  have hi2 : MemLp (fun ω ↦ X i ω - m) 2 P := (hX.2.2.1 i hi).sub (memLp_const m)
  simpa using hi2.integrable_norm_rpow two_ne_zero (by norm_num)

private lemma integrable_inner_const_incoming_sub {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    (v : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 1 ≤ i) :
    Integrable (fun ω ↦ ⟪v, X i ω - m⟫_ℝ) P := by
  have heq : (fun ω ↦ ⟪v, X i ω - m⟫_ℝ) =
      fun ω ↦ innerSLFlip ℝ v (X i ω) - ⟪m, v⟫_ℝ := by
    ext ω
    rw [inner_sub_right, real_inner_comm (X i ω) v, real_inner_comm m v]
    rfl
  rw [heq]
  exact ((innerSLFlip ℝ v).integrable_comp
    ((hX.2.2.1 i hi).integrable one_le_two)).sub (integrable_const _)

private lemma integral_inner_const_incoming_sub_eq_zero {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    (v : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 1 ≤ i) :
    ∫ ω, ⟪v, X i ω - m⟫_ℝ ∂P = 0 := by
  have heq : (fun ω ↦ ⟪v, X i ω - m⟫_ℝ) =
      fun ω ↦ innerSLFlip ℝ v (X i ω) - ⟪m, v⟫_ℝ := by
    ext ω
    rw [inner_sub_right, real_inner_comm (X i ω) v, real_inner_comm m v]
    rfl
  rw [heq, integral_sub ((innerSLFlip ℝ v).integrable_comp
      ((hX.2.2.1 i hi).integrable one_le_two)) (integrable_const _)]
  change (∫ ω, ⟪X i ω, v⟫_ℝ ∂P) - ∫ _, ⟪m, v⟫_ℝ ∂P = 0
  rw [integral_inner_left_eq hX hi v, integral_const, probReal_univ, one_smul, sub_self]

private lemma integrable_inner_incoming_sub {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Integrable (fun ω ↦ ⟪X i ω - m, X j ω - m⟫_ℝ) P := by
  have hmeas_inner : AEStronglyMeasurable (fun ω ↦ ⟪X i ω - m, X j ω - m⟫_ℝ) P :=
    (continuous_inner.measurable.comp
      (((hX.2.1 i hi).sub measurable_const).prodMk
        ((hX.2.1 j hj).sub measurable_const))).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (‖X i ω - m‖ ^ 2 + ‖X j ω - m‖ ^ 2) / 2) P :=
    ((integrable_norm_sub_sq_incoming hX hi).add
      (integrable_norm_sub_sq_incoming hX hj)).div_const 2
  refine hdom.mono' hmeas_inner (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs := abs_real_inner_le_norm (X i ω - m) (X j ω - m)
  nlinarith [sq_nonneg (‖X i ω - m‖ - ‖X j ω - m‖)]

private lemma integral_inner_incoming_sub_eq_zero {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    ∫ ω, ⟪X i ω - m, X j ω - m⟫_ℝ ∂P = 0 := by
  have hind_ij : IndepFun (X i) (X j) P := by
    have hidx : i - 1 ≠ j - 1 := by omega
    have h := hX.2.2.2.1.indepFun hidx
    rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at h
  have hint_coord : ∀ (k : ℕ) (hk : 1 ≤ k) (r : Fin d),
      Integrable (fun ω ↦ X k ω r - m r) P := by
    intro k hk r
    have heq : (fun ω ↦ X k ω r - m r) =
        fun ω ↦ innerSLFlip ℝ (EuclideanSpace.single r (1 : ℝ)) (X k ω) - m r := by
      ext ω; simp [EuclideanSpace.inner_single_right]
    rw [heq]
    exact ((innerSLFlip ℝ (EuclideanSpace.single r (1 : ℝ))).integrable_comp
      ((hX.2.2.1 k hk).integrable one_le_two)).sub (integrable_const _)
  have hcoord : ∀ r : Fin d,
      ∫ ω, (X i ω r - m r) * (X j ω r - m r) ∂P = 0 := by
    intro r
    have hmeas_r : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v r - m r) := by fun_prop
    have hind_r : IndepFun (fun ω ↦ X i ω r - m r) (fun ω ↦ X j ω r - m r) P :=
      hind_ij.comp hmeas_r hmeas_r
    rw [hind_r.integral_fun_mul_eq_mul_integral (hint_coord i hi r).aestronglyMeasurable
      (hint_coord j hj r).aestronglyMeasurable]
    have h0 : ∫ ω, (X i ω r - m r) ∂P = 0 := by
      have heq : (fun ω ↦ X i ω r - m r) =
          fun ω ↦ innerSLFlip ℝ (EuclideanSpace.single r (1 : ℝ)) (X i ω) - m r := by
        ext ω; simp [EuclideanSpace.inner_single_right]
      rw [heq, integral_sub ((innerSLFlip ℝ (EuclideanSpace.single r (1 : ℝ))).integrable_comp
          ((hX.2.2.1 i hi).integrable one_le_two)) (integrable_const _)]
      change (∫ ω, ⟪X i ω, EuclideanSpace.single r (1 : ℝ)⟫_ℝ ∂P) -
        ∫ _, m r ∂P = 0
      rw [integral_inner_left_eq hX hi (EuclideanSpace.single r (1 : ℝ)),
        integral_const, probReal_univ, one_smul]
      simp [EuclideanSpace.inner_single_right]
    rw [h0, zero_mul]
  have hinner_eq : (fun ω ↦ ⟪X i ω - m, X j ω - m⟫_ℝ) =
      fun ω ↦ ∑ r : Fin d, (X i ω r - m r) * (X j ω r - m r) := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner_eq, integral_sum_finset]
  · simp [hcoord]
  · intro r _
    have hmeas_r : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v r - m r) := by fun_prop
    exact (hind_ij.comp hmeas_r hmeas_r).integrable_mul
      (hint_coord i hi r) (hint_coord j hj r)

private lemma integral_sum_incoming_sub_sq {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ) (n : ℕ) :
    ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, (X j ω - m)‖ ^ 2 ∂P = (n : ℝ) * σ ^ 2 := by
  have hexpand : (fun ω ↦ ‖∑ j ∈ Finset.Icc 1 n, (X j ω - m)‖ ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ⟪X i ω - m, X j ω - m⟫_ℝ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  rw [hexpand, integral_sum_finset]
  · have hinner_sum : ∀ i ∈ Finset.Icc 1 n,
        (∫ ω, ∑ j ∈ Finset.Icc 1 n, ⟪X i ω - m, X j ω - m⟫_ℝ ∂P) = σ ^ 2 := by
      intro i hi
      rw [integral_sum_finset _ fun j hj ↦
        integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1]
      rw [Finset.sum_eq_single i]
      · simp_rw [real_inner_self_eq_norm_sq]
        exact integral_norm_sub_mean_sq_eq_sq hX (Finset.mem_Icc.mp hi).1
      · intro j hj hji
        exact integral_inner_incoming_sub_eq_zero hX (Finset.mem_Icc.mp hi).1
          (Finset.mem_Icc.mp hj).1 hji.symm
      · intro hnot; exact absurd hi hnot
    rw [Finset.sum_congr rfl hinner_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel]
  · intro i hi
    exact integrable_sum_finset _ fun j hj ↦
      integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1

omit [MeasurableSpace Ω] in
/-- Algebraic decomposition of $m_1(t_k) - X_k$ (`\eqref{eq:m_1-X_k}`, line 176):
$$m_1(t_k) - X_k = \frac{1}{N_0 + k}
  \left(\sum_{j=1}^{N_0} x_j^0 + \sum_{j=1}^{k-1} (X_j - X_k) - N_0 X_k\right).$$ -/
theorem moment1_sub_incoming_eq {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} (hk : 1 ≤ k) :
    moment1 N₀ t x ω (t k) - X k ω =
      (1 / (N₀ + k : ℝ)) •
        ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) +
          (∑ j ∈ Finset.Icc 1 (k - 1), (X j ω - X k ω)) -
          (N₀ : ℝ) • X k ω) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  have hNpos : (0 : ℝ) < (N₀ + (m + 1 : ℕ) : ℝ) := by positivity
  have hNne : (N₀ + (m + 1 : ℕ) : ℝ) ≠ 0 := hNpos.ne'
  rw [moment1_eq_of_mem_Ico_sum hN₀ ht hx ω ⟨le_rfl, ht.lt_succ (m + 1)⟩,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
  have hdiff_sum :
      ∑ j ∈ Finset.Icc 1 m, (X j ω - X (m + 1) ω) =
        (∑ j ∈ Finset.Icc 1 m, X j ω) - (m : ℝ) • X (m + 1) ω := by
    simp [Finset.sum_sub_distrib, Nat.card_Icc, Nat.cast_smul_eq_nsmul]
  have hsmul_N :
      (N₀ + (m + 1 : ℕ) : ℝ) • X (m + 1) ω =
        (N₀ : ℝ) • X (m + 1) ω + (m : ℝ) • X (m + 1) ω + X (m + 1) ω := by
    push_cast
    rw [add_smul, add_smul, one_smul, add_assoc]
  rw [hdiff_sum]
  calc (1 / (N₀ + (m + 1 : ℕ) : ℝ)) •
        ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) +
          ((∑ j ∈ Finset.Icc 1 m, X j ω) + X (m + 1) ω)) - X (m + 1) ω
      = (1 / (N₀ + (m + 1 : ℕ) : ℝ)) •
          (((∑ j ∈ Finset.Icc 1 N₀, x₀ j) +
            ((∑ j ∈ Finset.Icc 1 m, X j ω) + X (m + 1) ω)) -
            (N₀ + (m + 1 : ℕ) : ℝ) • X (m + 1) ω) := by
          rw [smul_sub, smul_smul, one_div_mul_cancel hNne, one_smul]
    _ = (1 / (N₀ + (m + 1 : ℕ) : ℝ)) •
          ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) +
            ((∑ j ∈ Finset.Icc 1 m, X j ω) - (m : ℝ) • X (m + 1) ω) -
            (N₀ : ℝ) • X (m + 1) ω) := by
          congr 1
          rw [hsmul_N]
          abel

/-- Second-moment identity for pairwise incoming opinion differences (`\eqref{eq:|X_j-X_k|^2}`,
line 180):
$$\mathbb{E}\!\left[\left\|\sum_{j=1}^{k-1} (X_j - X_k)\right\|^2\right] = k(k - 1)\sigma^2.$$ -/
theorem integral_norm_sum_incoming_diff_sq {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖∑ j ∈ Finset.Icc 1 (k - 1), (X j ω - X k ω)‖ ^ 2 ∂P =
      (k : ℝ) * ((k : ℝ) - 1) * σ ^ 2 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
  set S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ j ∈ Finset.Icc 1 p, (X j ω - m)
  set Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (p : ℝ) • (X (p + 1) ω - m)
  have hdecomp : (fun ω ↦ ‖∑ j ∈ Finset.Icc 1 p, (X j ω - X (p + 1) ω)‖ ^ 2) =
      fun ω ↦ ‖S ω‖ ^ 2 - 2 * ⟪S ω, Y ω⟫_ℝ + ‖Y ω‖ ^ 2 := by
    ext ω
    have hvec : ∑ j ∈ Finset.Icc 1 p, (X j ω - X (p + 1) ω) = S ω - Y ω := by
      have hterm : ∀ j ∈ Finset.Icc 1 p,
          X j ω - X (p + 1) ω = (X j ω - m) - (X (p + 1) ω - m) := fun j _ ↦ by abel
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hvec, norm_sub_sq_real]
  have hint_S2 : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P := by
    have hexp : (fun ω ↦ ‖S ω‖ ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, ⟪X i ω - m, X j ω - m⟫_ℝ := by
      ext ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    rw [hexp]
    exact integrable_sum_finset _ fun i hi ↦ integrable_sum_finset _ fun j hj ↦
      integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
  have hint_Y2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖Y ω‖ ^ 2) = fun ω ↦ ((p : ℝ) ^ 2) * ‖X (p + 1) ω - m‖ ^ 2 := by
      ext ω
      simp [Y, norm_smul, mul_pow]
    rw [heq]
    exact (integrable_norm_sub_sq_incoming hX (Nat.le_add_left 1 p)).const_mul _
  have hint_cross_raw : Integrable (fun ω ↦ ⟪S ω, Y ω⟫_ℝ) P := by
    have heq : (fun ω ↦ ⟪S ω, Y ω⟫_ℝ) =
        fun ω ↦ (p : ℝ) * ∑ j ∈ Finset.Icc 1 p, ⟪X j ω - m, X (p + 1) ω - m⟫_ℝ := by
      ext ω
      simp only [S, Y, inner_smul_right, sum_inner]
    rw [heq]
    refine Integrable.const_mul (integrable_sum_finset _ fun j hj ↦ ?_) _
    exact integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hj).1 (Nat.le_add_left 1 p)
  have hint_cross_zero : ∫ ω, ⟪S ω, Y ω⟫_ℝ ∂P = 0 := by
    have heq : (fun ω ↦ ⟪S ω, Y ω⟫_ℝ) =
        fun ω ↦ (p : ℝ) * ∑ j ∈ Finset.Icc 1 p, ⟪X j ω - m, X (p + 1) ω - m⟫_ℝ := by
      ext ω
      simp only [S, Y, inner_smul_right, sum_inner]
    rw [heq, integral_const_mul, integral_sum_finset]
    · have h0 : ∑ j ∈ Finset.Icc 1 p, ∫ ω, ⟪X j ω - m, X (p + 1) ω - m⟫_ℝ ∂P = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        exact integral_inner_incoming_sub_eq_zero hX hj_mem.1 (Nat.le_add_left 1 p) (by omega)
      rw [h0, mul_zero]
    · intro j hj
      exact integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hj).1 (Nat.le_add_left 1 p)
  rw [hdecomp,
    integral_add (f := fun ω ↦ ‖S ω‖ ^ 2 - 2 * ⟪S ω, Y ω⟫_ℝ)
      (hint_S2.sub (hint_cross_raw.const_mul 2)) hint_Y2,
    integral_sub hint_S2 (hint_cross_raw.const_mul 2),
    integral_const_mul, hint_cross_zero, mul_zero, sub_zero,
    integral_sum_incoming_sub_sq hX p]
  have hY2_val : ∫ ω, ‖Y ω‖ ^ 2 ∂P = ((p : ℝ) ^ 2) * σ ^ 2 := by
    have heq : (fun ω ↦ ‖Y ω‖ ^ 2) = fun ω ↦ ((p : ℝ) ^ 2) * ‖X (p + 1) ω - m‖ ^ 2 := by
      ext ω
      simp [Y, norm_smul, mul_pow]
    rw [heq, integral_const_mul, integral_norm_sub_mean_sq_eq_sq hX (Nat.le_add_left 1 p)]
  rw [hY2_val]
  ring

/-- Cross-term expectation identity (`\eqref{eq:cross_term}`, line 182):
$$\mathbb{E}\!\left[\left\langle \sum_{j=1}^{N_0} x_j^0 - N_0 X_k,\,
  \sum_{j=1}^{k-1} (X_j - X_k)\right\rangle\right] = N_0 (k - 1) \sigma^2.$$ -/
theorem integral_inner_initial_sub_incoming_diff {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (N₀ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ⟪(∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • X k ω,
        ∑ j ∈ Finset.Icc 1 (k - 1), (X j ω - X k ω)⟫_ℝ ∂P =
      (N₀ : ℝ) * ((k : ℝ) - 1) * σ ^ 2 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
  set u₀ : EuclideanSpace ℝ (Fin d) := (∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • m
  set Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X (p + 1) ω - m
  set S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ j ∈ Finset.Icc 1 p, (X j ω - m)
  have hexpand : (fun ω ↦ ⟪(∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • X (p + 1) ω,
      ∑ j ∈ Finset.Icc 1 p, (X j ω - X (p + 1) ω)⟫_ℝ) =
      fun ω ↦ ⟪u₀, S ω⟫_ℝ - (p : ℝ) * ⟪u₀, Z ω⟫_ℝ - (N₀ : ℝ) * ⟪Z ω, S ω⟫_ℝ +
        ((N₀ : ℝ) * (p : ℝ)) * ‖Z ω‖ ^ 2 := by
    ext ω
    have hleft : (∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • X (p + 1) ω =
        u₀ - (N₀ : ℝ) • Z ω := by
      dsimp [u₀, Z]
      rw [smul_sub]
      abel
    have hright : ∑ j ∈ Finset.Icc 1 p, (X j ω - X (p + 1) ω) = S ω - (p : ℝ) • Z ω := by
      have hterm : ∀ j ∈ Finset.Icc 1 p,
          X j ω - X (p + 1) ω = (X j ω - m) - Z ω := fun j _ ↦ by dsimp [Z]; abel
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hleft, hright, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    ring
  have hint1 : Integrable (fun ω ↦ ⟪u₀, S ω⟫_ℝ) P := by
    have heq : (fun ω ↦ ⟪u₀, S ω⟫_ℝ) = fun ω ↦ ∑ j ∈ Finset.Icc 1 p, ⟪u₀, X j ω - m⟫_ℝ := by
      ext ω; dsimp [S]; rw [inner_sum]
    rw [heq]
    exact integrable_sum_finset _ fun j hj ↦
      integrable_inner_const_incoming_sub hX u₀ (Finset.mem_Icc.mp hj).1
  have hint2 : Integrable (fun ω ↦ (p : ℝ) * ⟪u₀, Z ω⟫_ℝ) P :=
    (integrable_inner_const_incoming_sub hX u₀ (Nat.le_add_left 1 p)).const_mul _
  have hint3 : Integrable (fun ω ↦ (N₀ : ℝ) * ⟪Z ω, S ω⟫_ℝ) P := by
    have heq : (fun ω ↦ (N₀ : ℝ) * ⟪Z ω, S ω⟫_ℝ) =
        fun ω ↦ (N₀ : ℝ) * ∑ j ∈ Finset.Icc 1 p, ⟪X (p + 1) ω - m, X j ω - m⟫_ℝ := by
      ext ω; dsimp [S, Z]; rw [inner_sum]
    rw [heq]
    refine Integrable.const_mul (integrable_sum_finset _ fun j hj ↦ ?_) _
    exact integrable_inner_incoming_sub hX (Nat.le_add_left 1 p) (Finset.mem_Icc.mp hj).1
  have hint4 : Integrable (fun ω ↦ ((N₀ : ℝ) * (p : ℝ)) * ‖Z ω‖ ^ 2) P :=
    (integrable_norm_sub_sq_incoming hX (Nat.le_add_left 1 p)).const_mul _
  have hval1 : ∫ ω, ⟪u₀, S ω⟫_ℝ ∂P = 0 := by
    have heq : (fun ω ↦ ⟪u₀, S ω⟫_ℝ) = fun ω ↦ ∑ j ∈ Finset.Icc 1 p, ⟪u₀, X j ω - m⟫_ℝ := by
      ext ω; dsimp [S]; rw [inner_sum]
    rw [heq, integral_sum_finset]
    · exact Finset.sum_eq_zero fun j hj ↦
        integral_inner_const_incoming_sub_eq_zero hX u₀ (Finset.mem_Icc.mp hj).1
    · intro j hj
      exact integrable_inner_const_incoming_sub hX u₀ (Finset.mem_Icc.mp hj).1
  have hval2 : ∫ ω, (p : ℝ) * ⟪u₀, Z ω⟫_ℝ ∂P = 0 := by
    rw [integral_const_mul,
      integral_inner_const_incoming_sub_eq_zero hX u₀ (Nat.le_add_left 1 p), mul_zero]
  have hval3 : ∫ ω, (N₀ : ℝ) * ⟪Z ω, S ω⟫_ℝ ∂P = 0 := by
    have heq : (fun ω ↦ (N₀ : ℝ) * ⟪Z ω, S ω⟫_ℝ) =
        fun ω ↦ (N₀ : ℝ) * ∑ j ∈ Finset.Icc 1 p, ⟪X (p + 1) ω - m, X j ω - m⟫_ℝ := by
      ext ω; dsimp [S, Z]; rw [inner_sum]
    rw [heq, integral_const_mul, integral_sum_finset]
    · have h0 : ∑ j ∈ Finset.Icc 1 p, ∫ ω, ⟪X (p + 1) ω - m, X j ω - m⟫_ℝ ∂P = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        exact integral_inner_incoming_sub_eq_zero hX (Nat.le_add_left 1 p) hj_mem.1 (by omega)
      rw [h0, mul_zero]
    · intro j hj
      exact integrable_inner_incoming_sub hX (Nat.le_add_left 1 p) (Finset.mem_Icc.mp hj).1
  have hval4 : ∫ ω, ((N₀ : ℝ) * (p : ℝ)) * ‖Z ω‖ ^ 2 ∂P = (N₀ : ℝ) * (p : ℝ) * σ ^ 2 := by
    rw [integral_const_mul, integral_norm_sub_mean_sq_eq_sq hX (Nat.le_add_left 1 p), mul_assoc]
  rw [hexpand,
    integral_add
      (f := fun ω ↦ ⟪u₀, S ω⟫_ℝ - (p : ℝ) * ⟪u₀, Z ω⟫_ℝ - (N₀ : ℝ) * ⟪Z ω, S ω⟫_ℝ)
      ((hint1.sub hint2).sub hint3) hint4,
    integral_sub (f := fun ω ↦ ⟪u₀, S ω⟫_ℝ - (p : ℝ) * ⟪u₀, Z ω⟫_ℝ)
      (hint1.sub hint2) hint3,
    integral_sub hint1 hint2,
    hval1, hval2, hval3, hval4]
  ring

/-- Upper and lower expectation bounds for $\frac{1}{N_0 + k} \mathbb{E}[\|m_1(t_k) - X_k\|^2]$
(`\eqref{eq:Ineq1}` and `\eqref{eq:Ineq2}`, lines 185–186). -/
theorem expectation_moment1_sub_incoming_bounds {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hX : HasIIDIncomingOpinions P X m σ)
    {k : ℕ} (hk : 1 ≤ k) :
    let C₁ : ℝ := ‖(∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • m‖ ^ 2 + (N₀ : ℝ) ^ 2 * σ ^ 2
    (coeffC N₀ k / (N₀ + k : ℝ)) * σ ^ 2 ≤
      (1 / (N₀ + k : ℝ)) * ∫ ω, ‖moment1 N₀ t x ω (t k) - X k ω‖ ^ 2 ∂P ∧
    (1 / (N₀ + k : ℝ)) * ∫ ω, ‖moment1 N₀ t x ω (t k) - X k ω‖ ^ 2 ∂P ≤
      (coeffC N₀ k / (N₀ + k : ℝ)) * σ ^ 2 + C₁ / ((N₀ + k : ℝ) ^ 3) := by
  intro C₁
  have hNpos : (0 : ℝ) < (N₀ + k : ℝ) := by positivity
  have hNne : (N₀ + k : ℝ) ≠ 0 := hNpos.ne'
  set A : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • X k ω
  set B : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∑ j ∈ Finset.Icc 1 (k - 1), (X j ω - X k ω)
  set u₀ : EuclideanSpace ℝ (Fin d) := (∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • m
  have hint_A2 : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖A ω‖ ^ 2) =
        fun ω ↦ ‖u₀‖ ^ 2 - 2 * (N₀ : ℝ) * ⟪u₀, X k ω - m⟫_ℝ +
          ((N₀ : ℝ) ^ 2) * ‖X k ω - m‖ ^ 2 := by
      ext ω
      have hA_eq : A ω = u₀ - (N₀ : ℝ) • (X k ω - m) := by
        dsimp [A, u₀]
        rw [smul_sub]
        abel
      rw [hA_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [heq]
    exact ((integrable_const _).sub
      ((integrable_inner_const_incoming_sub hX u₀ hk).const_mul _)).add
      ((integrable_norm_sub_sq_incoming hX hk).const_mul _)
  have hA2_val : ∫ ω, ‖A ω‖ ^ 2 ∂P = C₁ := by
    have heq : (fun ω ↦ ‖A ω‖ ^ 2) =
        fun ω ↦ ‖u₀‖ ^ 2 - 2 * (N₀ : ℝ) * ⟪u₀, X k ω - m⟫_ℝ +
          ((N₀ : ℝ) ^ 2) * ‖X k ω - m‖ ^ 2 := by
      ext ω
      have hA_eq : A ω = u₀ - (N₀ : ℝ) • (X k ω - m) := by
        dsimp [A, u₀]
        rw [smul_sub]
        abel
      rw [hA_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [heq,
      integral_add
        (f := fun ω ↦ ‖u₀‖ ^ 2 - 2 * (N₀ : ℝ) * ⟪u₀, X k ω - m⟫_ℝ)
        ((integrable_const _).sub
          ((integrable_inner_const_incoming_sub hX u₀ hk).const_mul _))
        ((integrable_norm_sub_sq_incoming hX hk).const_mul _),
      integral_sub (integrable_const _)
        ((integrable_inner_const_incoming_sub hX u₀ hk).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_inner_const_incoming_sub_eq_zero hX u₀ hk, mul_zero, sub_zero,
      integral_const_mul, integral_norm_sub_mean_sq_eq_sq hX hk]
  have hint_B2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖B ω‖ ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - 1),
          ⟪X i ω - X k ω, X j ω - X k ω⟫_ℝ := by
      ext ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    rw [heq]
    refine integrable_sum_finset _ fun i hi ↦ integrable_sum_finset _ fun j hj ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪X i ω - X k ω, X j ω - X k ω⟫_ℝ) P :=
      (continuous_inner.measurable.comp
        (((hX.2.1 i hi1).sub (hX.2.1 k hk)).prodMk
          ((hX.2.1 j hj1).sub (hX.2.1 k hk)))).aestronglyMeasurable
    have hdom : Integrable
        (fun ω ↦ ‖X i ω - m‖ ^ 2 + ‖X j ω - m‖ ^ 2 + 2 * ‖X k ω - m‖ ^ 2) P :=
      ((integrable_norm_sub_sq_incoming hX hi1).add
        (integrable_norm_sub_sq_incoming hX hj1)).add
        ((integrable_norm_sub_sq_incoming hX hk).const_mul 2)
    refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have habs := abs_real_inner_le_norm (X i ω - X k ω) (X j ω - X k ω)
    have htri_i : ‖X i ω - X k ω‖ ≤ ‖X i ω - m‖ + ‖X k ω - m‖ := by
      simpa using norm_sub_le (X i ω - m) (X k ω - m)
    have htri_j : ‖X j ω - X k ω‖ ≤ ‖X j ω - m‖ + ‖X k ω - m‖ := by
      simpa using norm_sub_le (X j ω - m) (X k ω - m)
    nlinarith [norm_nonneg (X i ω - X k ω), norm_nonneg (X j ω - X k ω),
      norm_nonneg (X i ω - m), norm_nonneg (X j ω - m), norm_nonneg (X k ω - m),
      sq_nonneg (‖X i ω - m‖ - ‖X k ω - m‖), sq_nonneg (‖X j ω - m‖ - ‖X k ω - m‖),
      sq_nonneg (‖X i ω - X k ω‖ - ‖X j ω - X k ω‖)]
  have hint_AB : Integrable (fun ω ↦ ⟪A ω, B ω⟫_ℝ) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪A ω, B ω⟫_ℝ) P := by
      have hmeas_A : Measurable A :=
        measurable_const.sub ((hX.2.1 k hk).const_smul (N₀ : ℝ))
      have hmeas_B : Measurable B :=
        Finset.measurable_sum _ fun j hj ↦
          (hX.2.1 j (Finset.mem_Icc.mp hj).1).sub (hX.2.1 k hk)
      exact (continuous_inner.measurable.comp (hmeas_A.prodMk hmeas_B)).aestronglyMeasurable
    refine (hint_A2.add hint_B2).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    have habs := abs_real_inner_le_norm (A ω) (B ω)
    nlinarith [norm_nonneg (A ω), norm_nonneg (B ω), sq_nonneg (‖A ω‖ - ‖B ω‖)]
  have hnorm_sq : (fun ω ↦ ‖moment1 N₀ t x ω (t k) - X k ω‖ ^ 2) =
      fun ω ↦ (1 / ((N₀ + k : ℝ) ^ 2)) * (‖B ω‖ ^ 2 + ‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫_ℝ) := by
    ext ω
    rw [moment1_sub_incoming_eq hN₀ ht hx ω hk, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hNpos), mul_pow, one_div_pow]
    have hsum_eq : (∑ j ∈ Finset.Icc 1 N₀, x₀ j) +
        (∑ j ∈ Finset.Icc 1 (k - 1), (X j ω - X k ω)) - (N₀ : ℝ) • X k ω = A ω + B ω := by
      dsimp [A, B]; abel
    rw [hsum_eq, norm_add_sq_real]
    ring
  have hint_total :
      ∫ ω, ‖moment1 N₀ t x ω (t k) - X k ω‖ ^ 2 ∂P =
        (1 / ((N₀ + k : ℝ) ^ 2)) *
          (((k : ℝ) + 2 * (N₀ : ℝ)) * ((k : ℝ) - 1) * σ ^ 2 + C₁) := by
    rw [hnorm_sq, integral_const_mul,
      integral_add (f := fun ω ↦ ‖B ω‖ ^ 2 + ‖A ω‖ ^ 2)
        (hint_B2.add hint_A2) (hint_AB.const_mul 2),
      integral_add hint_B2 hint_A2, integral_const_mul,
      integral_norm_sum_incoming_diff_sq hX hk, hA2_val,
      integral_inner_initial_sub_incoming_diff hX x₀ N₀ hk]
    congr 1
    ring
  have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hid_main :
      (1 / (N₀ + k : ℝ)) *
        ((1 / ((N₀ + k : ℝ) ^ 2)) *
          (((k : ℝ) + 2 * (N₀ : ℝ)) * ((k : ℝ) - 1) * σ ^ 2 + C₁)) =
      (coeffC N₀ k / (N₀ + k : ℝ)) * σ ^ 2 + C₁ / ((N₀ + k : ℝ) ^ 3) := by
    rw [coeffC_def]
    field_simp [hNne]
  rw [hint_total, hid_main]
  refine ⟨?_, le_rfl⟩
  have hrem_nn : 0 ≤ C₁ / ((N₀ + k : ℝ) ^ 3) := div_nonneg hC1_nn (by positivity)
  linarith

/-- Expectation bound for the pre-arrival first-moment discrepancy (`\eqref{eq:Ineq3}`, line 188):
$$\frac{N_0 + k - 1}{(N_0 + k)^3} \mathbb{E}\!\left[\|X_k - m_1(t_{k-1})\|^2\right]
  \le \frac{C_2}{(N_0 + k)^2}$$
with $C_2 := 2\sigma^2 + \left\|\sum_{j=1}^{N_0} (x_j^0 - m)\right\|^2$. -/
theorem expectation_incoming_sub_prev_moment1_bound {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hX : HasIIDIncomingOpinions P X m σ)
    {k : ℕ} (hk : 1 ≤ k) :
    let C₂ : ℝ := 2 * σ ^ 2 + ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2
    ((N₀ + k - 1 : ℝ) / ((N₀ + k : ℝ) ^ 3)) *
      ∫ ω, ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ^ 2 ∂P ≤
        C₂ / ((N₀ + k : ℝ) ^ 2) := by
  intro C₂
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  have hNpos : (0 : ℝ) < (N₀ + (p + 1 : ℕ) : ℝ) := by positivity
  have hNp_pos : (0 : ℝ) < (N₀ + p : ℝ) := by positivity
  set A₀ : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)
  set Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X (p + 1) ω - m
  set M_prev : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ moment1 N₀ t x ω (t p) - m
  have hM_eq : ∀ ω, M_prev ω =
      (1 / (N₀ + p : ℝ)) • (A₀ + ∑ j ∈ Finset.Icc 1 p, (X j ω - m)) := by
    intro ω
    dsimp [M_prev]
    rw [moment1_eq_of_mem_Ico_sum hN₀ ht hx ω ⟨le_rfl, ht.lt_succ p⟩]
    have hsmul_m : (N₀ + p : ℝ) • m =
        (∑ _j ∈ Finset.Icc 1 N₀, m) + ∑ _j ∈ Finset.Icc 1 p, m := by
      simp [Nat.card_Icc, add_smul, Nat.cast_smul_eq_nsmul]
    calc (1 / (N₀ + p : ℝ)) •
          ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) + ∑ j ∈ Finset.Icc 1 p, X j ω) - m
        = (1 / (N₀ + p : ℝ)) •
            (((∑ j ∈ Finset.Icc 1 N₀, x₀ j) + ∑ j ∈ Finset.Icc 1 p, X j ω) -
              (N₀ + p : ℝ) • m) := by
          rw [smul_sub, smul_smul, one_div_mul_cancel hNp_pos.ne', one_smul]
      _ = (1 / (N₀ + p : ℝ)) • (A₀ + ∑ j ∈ Finset.Icc 1 p, (X j ω - m)) := by
          rw [hsmul_m]
          congr 1
          simp only [A₀, Finset.sum_sub_distrib]
          abel
  have hint_Z2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
    integrable_norm_sub_sq_incoming hX (Nat.le_add_left 1 p)
  have hint_M2 : Integrable (fun ω ↦ ‖M_prev ω‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖M_prev ω‖ ^ 2) =
        fun ω ↦ (1 / ((N₀ + p : ℝ) ^ 2)) *
          (‖A₀‖ ^ 2 + 2 * ⟪A₀, ∑ j ∈ Finset.Icc 1 p, (X j ω - m)⟫_ℝ +
            ‖∑ j ∈ Finset.Icc 1 p, (X j ω - m)‖ ^ 2) := by
      ext ω
      rw [hM_eq ω, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNp_pos),
        mul_pow, one_div_pow, norm_add_sq_real]
    rw [heq]
    refine Integrable.const_mul (((integrable_const _).add ?_).add ?_) _
    · have hsum_eq : (fun ω ↦ 2 * ⟪A₀, ∑ j ∈ Finset.Icc 1 p, (X j ω - m)⟫_ℝ) =
          fun ω ↦ 2 * ∑ j ∈ Finset.Icc 1 p, ⟪A₀, X j ω - m⟫_ℝ := by
        ext ω; rw [inner_sum]
      rw [hsum_eq]
      exact (integrable_sum_finset _ fun j hj ↦
        integrable_inner_const_incoming_sub hX A₀ (Finset.mem_Icc.mp hj).1).const_mul 2
    · have hexp : (fun ω ↦ ‖∑ j ∈ Finset.Icc 1 p, (X j ω - m)‖ ^ 2) =
          fun ω ↦ ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, ⟪X i ω - m, X j ω - m⟫_ℝ := by
        ext ω
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
      rw [hexp]
      exact integrable_sum_finset _ fun i hi ↦ integrable_sum_finset _ fun j hj ↦
        integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
  have hint_cross : Integrable (fun ω ↦ ⟪Z ω, M_prev ω⟫_ℝ) P := by
    have heq : (fun ω ↦ ⟪Z ω, M_prev ω⟫_ℝ) =
        fun ω ↦ (1 / (N₀ + p : ℝ)) *
          (⟪A₀, X (p + 1) ω - m⟫_ℝ +
            ∑ j ∈ Finset.Icc 1 p, ⟪X (p + 1) ω - m, X j ω - m⟫_ℝ) := by
      ext ω
      rw [hM_eq ω, inner_smul_right, inner_add_right, inner_sum (s := Finset.Icc 1 p),
        real_inner_comm (Z ω) A₀]
    rw [heq]
    refine Integrable.const_mul ((integrable_inner_const_incoming_sub hX A₀
      (Nat.le_add_left 1 p)).add (integrable_sum_finset _ fun j hj ↦ ?_)) _
    exact integrable_inner_incoming_sub hX (Nat.le_add_left 1 p) (Finset.mem_Icc.mp hj).1
  have hval_cross : ∫ ω, ⟪Z ω, M_prev ω⟫_ℝ ∂P = 0 := by
    have heq : (fun ω ↦ ⟪Z ω, M_prev ω⟫_ℝ) =
        fun ω ↦ (1 / (N₀ + p : ℝ)) *
          (⟪A₀, X (p + 1) ω - m⟫_ℝ +
            ∑ j ∈ Finset.Icc 1 p, ⟪X (p + 1) ω - m, X j ω - m⟫_ℝ) := by
      ext ω
      rw [hM_eq ω, inner_smul_right, inner_add_right, inner_sum (s := Finset.Icc 1 p),
        real_inner_comm (Z ω) A₀]
    rw [heq, integral_const_mul,
      integral_add (integrable_inner_const_incoming_sub hX A₀ (Nat.le_add_left 1 p))
        (integrable_sum_finset _ fun j hj ↦
          integrable_inner_incoming_sub hX (Nat.le_add_left 1 p) (Finset.mem_Icc.mp hj).1),
      integral_inner_const_incoming_sub_eq_zero hX A₀ (Nat.le_add_left 1 p), zero_add,
      integral_sum_finset]
    · have h0 : ∑ j ∈ Finset.Icc 1 p, ∫ ω, ⟪X (p + 1) ω - m, X j ω - m⟫_ℝ ∂P = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        exact integral_inner_incoming_sub_eq_zero hX (Nat.le_add_left 1 p) hj_mem.1 (by omega)
      rw [h0, mul_zero]
    · intro j hj
      exact integrable_inner_incoming_sub hX (Nat.le_add_left 1 p) (Finset.mem_Icc.mp hj).1
  have horth :
      ∫ ω, ‖X (p + 1) ω - moment1 N₀ t x ω (t p)‖ ^ 2 ∂P =
        σ ^ 2 + (‖A₀‖ ^ 2 + (p : ℝ) * σ ^ 2) / ((N₀ + p : ℝ) ^ 2) := by
    have heq : (fun ω ↦ ‖X (p + 1) ω - moment1 N₀ t x ω (t p)‖ ^ 2) =
        fun ω ↦ ‖Z ω‖ ^ 2 - 2 * ⟪Z ω, M_prev ω⟫_ℝ + ‖M_prev ω‖ ^ 2 := by
      ext ω
      have hdiff : X (p + 1) ω - moment1 N₀ t x ω (t p) = Z ω - M_prev ω := by
        dsimp [Z, M_prev]; abel
      rw [hdiff, norm_sub_sq_real]
    rw [heq,
      integral_add (f := fun ω ↦ ‖Z ω‖ ^ 2 - 2 * ⟪Z ω, M_prev ω⟫_ℝ)
        (hint_Z2.sub (hint_cross.const_mul 2)) hint_M2,
      integral_sub hint_Z2 (hint_cross.const_mul 2),
      integral_const_mul, hval_cross, mul_zero, sub_zero,
      integral_norm_sub_mean_sq_eq_sq hX (Nat.le_add_left 1 p),
      corollary_1_centered_sq hN₀ ht hx hX ⟨le_rfl, ht.lt_succ p⟩]
  have hNp_ge1 : (1 : ℝ) ≤ (N₀ + p : ℝ) := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN₀
    linarith [show (0 : ℝ) ≤ (p : ℝ) by positivity]
  have hNp_sq_ge1 : (1 : ℝ) ≤ (N₀ + p : ℝ) ^ 2 := by nlinarith
  have hp_le_sq : (p : ℝ) ≤ (N₀ + p : ℝ) ^ 2 := by
    have hp_le : (p : ℝ) ≤ (N₀ + p : ℝ) := by linarith [show (0 : ℝ) ≤ (N₀ : ℝ) by positivity]
    nlinarith
  have hinner_bound :
      ∫ ω, ‖X (p + 1) ω - moment1 N₀ t x ω (t p)‖ ^ 2 ∂P ≤ C₂ := by
    rw [horth]
    have hfrac_le :
        (‖A₀‖ ^ 2 + (p : ℝ) * σ ^ 2) / ((N₀ + p : ℝ) ^ 2) ≤ ‖A₀‖ ^ 2 + σ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hNp_pos)]
      nlinarith [sq_nonneg ‖A₀‖, sq_nonneg σ]
    dsimp [C₂, A₀]
    linarith
  have hpref_nn : 0 ≤ (N₀ + (p + 1 : ℕ) - 1 : ℝ) / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 3) := by
    have hnum : 0 ≤ (N₀ : ℝ) + ((p + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith [show (0 : ℝ) ≤ (N₀ : ℝ) by positivity, show (0 : ℝ) ≤ (p : ℝ) by positivity]
    exact div_nonneg hnum (by positivity)
  have hpref_le :
      (N₀ + (p + 1 : ℕ) - 1 : ℝ) / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 3) ≤
        1 / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 2) := by
    have hnum_le : (N₀ + (p + 1 : ℕ) - 1 : ℝ) ≤ (N₀ + (p + 1 : ℕ) : ℝ) := by linarith
    calc (N₀ + (p + 1 : ℕ) - 1 : ℝ) / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 3)
        ≤ (N₀ + (p + 1 : ℕ) : ℝ) / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 1 / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 2) := by
          field_simp [hNpos.ne']
  calc ((N₀ + (p + 1 : ℕ) - 1 : ℝ) / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 3)) *
        ∫ ω, ‖X (p + 1) ω - moment1 N₀ t x ω (t p)‖ ^ 2 ∂P
      ≤ (1 / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 2)) * C₂ :=
        mul_le_mul hpref_le hinner_bound
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = C₂ / ((N₀ + (p + 1 : ℕ) : ℝ) ^ 2) := by ring

end ExpectationEstimates

/-! ### 4. Commuting Limits and Derivatives with Expectation & Proposition 2 -/

section Proposition2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def initialPlusIncomingEnergy (N₀ : ℕ)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : ℝ :=
  (1 / (N₀ + k : ℝ)) *
    ((∑ j ∈ Finset.Icc 1 N₀, ‖x₀ j‖ ^ 2) + ∑ j ∈ Finset.Icc 1 k, ‖X j ω‖ ^ 2)

private lemma integrable_initialPlusIncomingEnergy {N₀ : ℕ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ) (k : ℕ) :
    Integrable (initialPlusIncomingEnergy N₀ x₀ X k) P := by
  refine Integrable.const_mul ((integrable_const _).add (integrable_sum_finset _ fun j hj ↦ ?_)) _
  simpa using (hX.2.2.1 j (Finset.mem_Icc.mp hj).1).integrable_norm_rpow two_ne_zero (by norm_num)

omit [MeasurableSpace Ω] in
private lemma varianceFunctional_le_initialPlusIncomingEnergy {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    varianceFunctional N₀ t x ω s ≤ initialPlusIncomingEnergy N₀ x₀ X k ω := by
  have hv : varianceFunctional N₀ t x ω s ≤ moment2 N₀ t x ω s := by
    rw [varianceFunctional_eq_moment2_sub_norm_sq hN₀ t x ω s]
    linarith [sq_nonneg ‖moment1 N₀ t x ω s‖]
  exact hv.trans (moment2_le_initial_plus_incoming hN₀ ht hψ hx ω hs)

private lemma measurable_dissipation {N₀ : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_meas : IsMeasurableOpinionProcess N₀ t x) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω ↦ dissipation N₀ t ψ x ω s) := by
  obtain ⟨_, _, K, hK⟩ := hψ
  have hψ_cont : Continuous (fun r : ℝ ↦ ψ (max r 0)) :=
    hK.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  simp only [dissipation_def]
  refine (Finset.measurable_sum _ fun i hi ↦ Finset.measurable_sum _ fun j hj ↦ ?_).const_mul _
  have hnorm : Measurable (fun ω ↦ ‖x j ω s - x i ω s‖) :=
    ((hx_meas s hs j hj).sub (hx_meas s hs i hi)).norm
  have hpsi : Measurable (fun ω ↦ ψ ‖x j ω s - x i ω s‖) := by
    have heq : (fun ω ↦ ψ ‖x j ω s - x i ω s‖) = fun ω ↦ ψ (max ‖x j ω s - x i ω s‖ 0) := by
      ext ω; rw [max_eq_left (norm_nonneg _)]
    rw [heq]
    exact hψ_cont.measurable.comp hnorm
  exact hpsi.mul (hnorm.pow_const 2)

/-- Right-continuity of `expectedVariance P N₀ t x` at `t k` within `[t k, ∞)`
(Section 3.2, line 189). -/
theorem continuousWithinAt_expectedVariance_Ici {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (k : ℕ) :
    ContinuousWithinAt (expectedVariance P N₀ t x) (Set.Ici (t k)) (t k) := by
  rw [ContinuousWithinAt, expectedVariance_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (initialPlusIncomingEnergy N₀ x₀ X k) ?_ ?_ (integrable_initialPlusIncomingEnergy hX k) ?_
  · filter_upwards [Ico_mem_nhdsGE (ht.lt_succ k)] with s hs
    exact (measurable_varianceFunctional hx_meas ((ht.nonneg k).trans hs.1)).aestronglyMeasurable
  · filter_upwards [Ico_mem_nhdsGE (ht.lt_succ k)] with s hs
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (varianceFunctional_nonneg N₀ t x ω s)]
    exact varianceFunctional_le_initialPlusIncomingEnergy hN₀ ht hψ hx ω hs
  · exact Eventually.of_forall fun ω ↦
      (continuousWithinAt_varianceFunctional_Ici hN₀ ht hx ω k).tendsto

private lemma integrable_leftLimAt_varianceFunctional {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k)) P := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have hlt : t p < t (p + 1) := ht.lt_succ p
  let u : ℕ → ℝ := fun n ↦ t (p + 1) - (t (p + 1) - t p) / (n + 2 : ℝ)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo (t p) (t (p + 1)) := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hn_gt1 : (1 : ℝ) < (n + 2 : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hdiv_pos : 0 < (t (p + 1) - t p) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hlt) hn_pos
    have hdiv_lt : (t (p + 1) - t p) / (n + 2 : ℝ) < t (p + 1) - t p :=
      div_lt_self (sub_pos.mpr hlt) hn_gt1
    exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hu_tendsto : Tendsto u atTop (𝓝[<] (t (p + 1))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hu_mem n).2⟩
    have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ ↦ t (p + 1) - (t (p + 1) - t p) * (n + 2 : ℝ)⁻¹)
        atTop (𝓝 (t (p + 1) - (t (p + 1) - t p) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    simpa [u, div_eq_mul_inv] using hsub
  have htend_ω : ∀ ω : Ω, Tendsto (fun n ↦ varianceFunctional N₀ t x ω (u n)) atTop
      (𝓝 (ODE.leftLimAt (varianceFunctional N₀ t x ω) (t (p + 1)))) := by
    intro ω
    have hlim := tendsto_varianceFunctional_nhdsLT hN₀ ht hψ hx ω (Nat.le_add_left 1 p)
    rw [← leftLimAt_varianceFunctional_eq hN₀ ht hψ hx ω (Nat.le_add_left 1 p)] at hlim
    exact hlim.comp hu_tendsto
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ODE.leftLimAt (varianceFunctional N₀ t x ω) (t (p + 1))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (measurable_varianceFunctional hx_meas
        ((ht.nonneg p).trans (hu_mem n).1.le)).aestronglyMeasurable)
      (Eventually.of_forall htend_ω)
  refine (integrable_initialPlusIncomingEnergy (N₀ := N₀) (x₀ := x₀) hX p).mono' hmeas
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ ODE.leftLimAt (varianceFunctional N₀ t x ω) (t (p + 1)) :=
    ge_of_tendsto' (htend_ω ω) fun n ↦ varianceFunctional_nonneg N₀ t x ω (u n)
  have hle : ODE.leftLimAt (varianceFunctional N₀ t x ω) (t (p + 1)) ≤
      initialPlusIncomingEnergy N₀ x₀ X p ω :=
    le_of_tendsto' (htend_ω ω) fun n ↦
      varianceFunctional_le_initialPlusIncomingEnergy hN₀ ht hψ hx ω
        ⟨(hu_mem n).1.le, (hu_mem n).2⟩
  rwa [Real.norm_of_nonneg hnn]

/-- Left-hand limit of `expectedVariance P N₀ t x` at arrival time `t k` (`k ≥ 1`)
(Section 3.2, line 189). -/
theorem tendsto_expectedVariance_nhdsLT {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (expectedVariance P N₀ t x) (𝓝[<] (t k))
      (𝓝 (∫ ω, ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k) ∂P)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have heq_fn : expectedVariance P N₀ t x = fun s ↦ ∫ ω, varianceFunctional N₀ t x ω s ∂P := rfl
  rw [heq_fn]
  refine tendsto_integral_filter_of_dominated_convergence
    (initialPlusIncomingEnergy N₀ x₀ X p) ?_ ?_ (integrable_initialPlusIncomingEnergy hX p) ?_
  · filter_upwards [Ioo_mem_nhdsLT (ht.lt_succ p)] with s hs
    exact (measurable_varianceFunctional hx_meas ((ht.nonneg p).trans hs.1.le)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT (ht.lt_succ p)] with s hs
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (varianceFunctional_nonneg N₀ t x ω s)]
    exact varianceFunctional_le_initialPlusIncomingEnergy hN₀ ht hψ hx ω ⟨hs.1.le, hs.2⟩
  · refine Eventually.of_forall fun ω ↦ ?_
    have hlim := tendsto_varianceFunctional_nhdsLT hN₀ ht hψ hx ω (Nat.le_add_left 1 p)
    rwa [← leftLimAt_varianceFunctional_eq hN₀ ht hψ hx ω (Nat.le_add_left 1 p)] at hlim

/-- Left-hand limit identity `ODE.leftLimAt (expectedVariance ...) (t k) = 𝔼[V(t_k^-)]`
for `k ≥ 1`. -/
theorem leftLimAt_expectedVariance_eq {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {k : ℕ} (hk : 1 ≤ k) :
    ODE.leftLimAt (expectedVariance P N₀ t x) (t k) =
      ∫ ω, ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k) ∂P :=
  ODE.leftLimAt_eq_of_tendsto (tendsto_expectedVariance_nhdsLT hN₀ ht hψ hx hx_meas hX hk)

private lemma hasDerivAt_and_integrable_dissipation {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    Integrable (fun ω ↦ dissipation N₀ t ψ x ω s) P ∧
      HasDerivAt (expectedVariance P N₀ t x) (∫ ω, dissipation N₀ t ψ x ω s ∂P) s := by
  have hψ_max_pos : 0 < ψ_max := hψ.1.trans_le ((hψ.2.1 0 le_rfl).1.trans (hψ.2.1 0 le_rfl).2)
  have hψ_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r := fun r hr ↦ hψ.1.le.trans (hψ.2.1 r hr).1
  let bound : Ω → ℝ := fun ω ↦ 2 * ψ_max * initialPlusIncomingEnergy N₀ x₀ X k ω
  have hbound_int : Integrable bound P :=
    (integrable_initialPlusIncomingEnergy hX k).const_mul (2 * ψ_max)
  have hIoo_nhds : Set.Ioo (t k) (t (k + 1)) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hF_meas : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable (fun ω ↦ varianceFunctional N₀ t x ω u) P := by
    filter_upwards [hIoo_nhds] with u hu
    exact (measurable_varianceFunctional hx_meas ((ht.nonneg k).trans hu.1.le)).aestronglyMeasurable
  have hF_int : Integrable (fun ω ↦ varianceFunctional N₀ t x ω s) P :=
    integrable_varianceFunctional hN₀ ht hψ hx hx_meas hX ((ht.nonneg k).trans hs.1.le)
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ dissipation N₀ t ψ x ω s) P :=
    (measurable_dissipation hψ hx_meas ((ht.nonneg k).trans hs.1.le)).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ u ∈ Set.Ioo (t k) (t (k + 1)),
      ‖dissipation N₀ t ψ x ω u‖ ≤ bound ω := by
    refine Eventually.of_forall fun ω u hu ↦ ?_
    have hnonpos := dissipation_nonpos hψ_nn N₀ t x ω u
    have hlower := dissipation_ge_neg_two_mul_variance hN₀ t hψ x ω u
    have hv_le := varianceFunctional_le_initialPlusIncomingEnergy hN₀ ht hψ hx ω ⟨hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
    dsimp [bound]
    nlinarith
  have h_diff : ∀ᵐ ω ∂P, ∀ u ∈ Set.Ioo (t k) (t (k + 1)),
      HasDerivAt (fun r ↦ varianceFunctional N₀ t x ω r) (dissipation N₀ t ψ x ω u) u :=
    Eventually.of_forall fun ω _ hu ↦ hasDerivAt_varianceFunctional hN₀ ht hx ω k hu
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hIoo_nhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff

/-- Differentiation under the expectation on interior intervals:
$$\frac{d}{ds} \mathbb{E}[\mathcal{V}(\{x(s)\})] = \mathbb{E}[D(s)], \qquad s \in (t_k, t_{k+1})$$
(Section 3.2, line 162). -/
theorem hasDerivAt_expectedVariance {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    HasDerivAt (expectedVariance P N₀ t x) (∫ ω, dissipation N₀ t ψ x ω s ∂P) s :=
  (hasDerivAt_and_integrable_dissipation hN₀ ht hψ hx hx_meas hX k hs).2

/-- Differentiability of `expectedVariance P N₀ t x` on interior intervals $(t_k, t_{k+1})$. -/
theorem differentiableAt_expectedVariance {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    DifferentiableAt ℝ (expectedVariance P N₀ t x) s :=
  (hasDerivAt_expectedVariance hN₀ ht hψ hx hx_meas hX k hs).differentiableAt

/-- Interior differential upper bound (`\eqref{eq:Variance_dissipation}`, line 155):
$$\frac{d}{ds} \mathbb{E}[\mathcal{V}(\{x(s)\})] \le -\psi_* \mathbb{E}[\mathcal{V}(\{x(s)\})],
  \qquad s \in (t_k, t_{k+1}).$$ -/
theorem deriv_expectedVariance_le_neg_mul {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    deriv (expectedVariance P N₀ t x) s ≤ -ψ_min * expectedVariance P N₀ t x s := by
  obtain ⟨hint_D, hderiv⟩ := hasDerivAt_and_integrable_dissipation hN₀ ht hψ hx hx_meas hX k hs
  have hint_V : Integrable (fun ω ↦ varianceFunctional N₀ t x ω s) P :=
    integrable_varianceFunctional hN₀ ht hψ hx hx_meas hX ((ht.nonneg k).trans hs.1.le)
  rw [hderiv.deriv, expectedVariance_def, ← integral_const_mul]
  exact integral_mono hint_D (hint_V.const_mul (-ψ_min)) fun ω ↦
    dissipation_le_neg_mul_variance hN₀ t hψ x ω s

/-- Interior differential lower bound (Section 4, Proof of Theorem 1):
$$-2\psi_M \mathbb{E}[\mathcal{V}(\{x(s)\})] \le \frac{d}{ds} \mathbb{E}[\mathcal{V}(\{x(s)\})],
  \qquad s \in (t_k, t_{k+1}).$$ -/
theorem deriv_expectedVariance_ge_neg_two_mul {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    -2 * ψ_max * expectedVariance P N₀ t x s ≤ deriv (expectedVariance P N₀ t x) s := by
  obtain ⟨hint_D, hderiv⟩ := hasDerivAt_and_integrable_dissipation hN₀ ht hψ hx hx_meas hX k hs
  have hint_V : Integrable (fun ω ↦ varianceFunctional N₀ t x ω s) P :=
    integrable_varianceFunctional hN₀ ht hψ hx hx_meas hX ((ht.nonneg k).trans hs.1.le)
  rw [hderiv.deriv, expectedVariance_def, ← integral_const_mul]
  exact integral_mono (hint_V.const_mul (-2 * ψ_max)) hint_D fun ω ↦
    dissipation_ge_neg_two_mul_variance hN₀ t hψ x ω s

/-- Jump discontinuity bounds for $\mathbb{E}[\mathcal{V}(\{x(t_k)\})]$ at arrival time $t_k$
($k \ge 1$) (`\eqref{eq:Upper_Lower_bound}`, line 157), with constant
$C = C_1 + C_2$ independent of $k$. -/
theorem jumpAt_expectedVariance_bounds {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {k : ℕ} (hk : 1 ≤ k) :
    let C : ℝ :=
      (‖(∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • m‖ ^ 2 + (N₀ : ℝ) ^ 2 * σ ^ 2) +
        (2 * σ ^ 2 + ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2)
    (1 / (N₀ + k : ℝ)) *
        (coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k)) ≤
      ODE.jumpAt (expectedVariance P N₀ t x) (t k) ∧
    ODE.jumpAt (expectedVariance P N₀ t x) (t k) ≤
      (1 / (N₀ + k : ℝ)) *
        (coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k)) +
          C / ((N₀ + k : ℝ) ^ 2) := by
  intro C
  have hNpos : (0 : ℝ) < (N₀ + k : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N₀ + k : ℝ) := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN₀
    linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hint_Vtk : Integrable (fun ω ↦ varianceFunctional N₀ t x ω (t k)) P :=
    integrable_varianceFunctional hN₀ ht hψ hx hx_meas hX (ht.nonneg k)
  have hint_Vlim : Integrable (fun ω ↦ ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k)) P :=
    integrable_leftLimAt_varianceFunctional hN₀ ht hψ hx hx_meas hX hk
  have hint_term1 : Integrable (fun ω ↦ ‖X k ω - moment1 N₀ t x ω (t k)‖ ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖X k ω - moment1 N₀ t x ω (t k)‖ ^ 2) P :=
      (((hX.2.1 k hk).sub (measurable_moment1 hx_meas (ht.nonneg k))).norm.pow_const
        2).aestronglyMeasurable
    have hdom : Integrable
        (fun ω ↦ 2 * ‖X k ω - m‖ ^ 2 + 2 * ‖moment1 N₀ t x ω (t k) - m‖ ^ 2) P := by
      refine ((integrable_norm_sub_sq_incoming hX hk).const_mul 2).add ?_
      have hmeas_m1 : AEStronglyMeasurable (fun ω ↦ ‖moment1 N₀ t x ω (t k) - m‖ ^ 2) P :=
        (((measurable_moment1 hx_meas (ht.nonneg k)).sub measurable_const).norm.pow_const
          2).aestronglyMeasurable
      refine ((integrable_meanSquareErrorToMean hN₀ ht hψ hx hx_meas hX (ht.nonneg k)).mono'
        hmeas_m1 (Eventually.of_forall fun ω ↦ ?_)).const_mul 2
      rw [Real.norm_of_nonneg (sq_nonneg _),
        meanSquareErrorToMean_eq_varianceFunctional_add hN₀ t x m ω (t k)]
      linarith [varianceFunctional_nonneg N₀ t x ω (t k)]
    refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖X k ω - moment1 N₀ t x ω (t k)‖ ≤
        ‖X k ω - m‖ + ‖moment1 N₀ t x ω (t k) - m‖ := by
      simpa using norm_sub_le (X k ω - m) (moment1 N₀ t x ω (t k) - m)
    nlinarith [norm_nonneg (X k ω - moment1 N₀ t x ω (t k)),
      norm_nonneg (X k ω - m), norm_nonneg (moment1 N₀ t x ω (t k) - m),
      sq_nonneg (‖X k ω - m‖ - ‖moment1 N₀ t x ω (t k) - m‖)]
  have hint_term2 : Integrable (fun ω ↦ ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ^ 2) P := by
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ^ 2) P :=
      (((hX.2.1 k hk).sub (measurable_moment1 hx_meas (ht.nonneg (k - 1)))).norm.pow_const
        2).aestronglyMeasurable
    have hdom : Integrable
        (fun ω ↦ 2 * ‖X k ω - m‖ ^ 2 + 2 * ‖moment1 N₀ t x ω (t (k - 1)) - m‖ ^ 2) P := by
      refine ((integrable_norm_sub_sq_incoming hX hk).const_mul 2).add ?_
      have hmeas_m1 : AEStronglyMeasurable (fun ω ↦ ‖moment1 N₀ t x ω (t (k - 1)) - m‖ ^ 2) P :=
        (((measurable_moment1 hx_meas (ht.nonneg (k - 1))).sub measurable_const).norm.pow_const
          2).aestronglyMeasurable
      refine ((integrable_meanSquareErrorToMean hN₀ ht hψ hx hx_meas hX
        (ht.nonneg (k - 1))).mono' hmeas_m1 (Eventually.of_forall fun ω ↦ ?_)).const_mul 2
      rw [Real.norm_of_nonneg (sq_nonneg _),
        meanSquareErrorToMean_eq_varianceFunctional_add hN₀ t x m ω (t (k - 1))]
      linarith [varianceFunctional_nonneg N₀ t x ω (t (k - 1))]
    refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ≤
        ‖X k ω - m‖ + ‖moment1 N₀ t x ω (t (k - 1)) - m‖ := by
      simpa using norm_sub_le (X k ω - m) (moment1 N₀ t x ω (t (k - 1)) - m)
    nlinarith [norm_nonneg (X k ω - moment1 N₀ t x ω (t (k - 1))),
      norm_nonneg (X k ω - m), norm_nonneg (moment1 N₀ t x ω (t (k - 1)) - m),
      sq_nonneg (‖X k ω - m‖ - ‖moment1 N₀ t x ω (t (k - 1)) - m‖)]
  have hjump_int :
      ODE.jumpAt (expectedVariance P N₀ t x) (t k) =
        (1 / (N₀ + k : ℝ)) * ∫ ω, ‖moment1 N₀ t x ω (t k) - X k ω‖ ^ 2 ∂P +
          (((N₀ + k - 1 : ℝ)) / ((N₀ + k : ℝ) ^ 3)) *
            ∫ ω, ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ^ 2 ∂P -
          (1 / (N₀ + k : ℝ)) * ODE.leftLimAt (expectedVariance P N₀ t x) (t k) := by
    rw [ODE.jumpAt_def, expectedVariance_def,
      leftLimAt_expectedVariance_eq hN₀ ht hψ hx hx_meas hX hk,
      ← integral_sub hint_Vtk hint_Vlim]
    have hfun : (fun ω ↦ varianceFunctional N₀ t x ω (t k) -
        ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k)) =
        fun ω ↦ (1 / (N₀ + k : ℝ)) * ‖X k ω - moment1 N₀ t x ω (t k)‖ ^ 2 +
          (((N₀ + k - 1 : ℝ)) / ((N₀ + k : ℝ) ^ 3)) *
            ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ^ 2 -
          (1 / (N₀ + k : ℝ)) * ODE.leftLimAt (varianceFunctional N₀ t x ω) (t k) := by
      ext ω
      rw [← ODE.jumpAt_def]
      exact jumpAt_varianceFunctional_eq hN₀ ht hψ hx ω hk
    rw [hfun,
      integral_sub
        (f := fun ω ↦ (1 / (N₀ + k : ℝ)) * ‖X k ω - moment1 N₀ t x ω (t k)‖ ^ 2 +
          (((N₀ + k - 1 : ℝ)) / ((N₀ + k : ℝ) ^ 3)) *
            ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ^ 2)
        ((hint_term1.const_mul _).add (hint_term2.const_mul _)) (hint_Vlim.const_mul _),
      integral_add (hint_term1.const_mul _) (hint_term2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp_rw [norm_sub_rev (X k _)]
  obtain ⟨hb1_lo, hb1_hi⟩ := expectation_moment1_sub_incoming_bounds hN₀ ht hx hX hk
  have hb2_hi := expectation_incoming_sub_prev_moment1_bound hN₀ ht hx hX hk
  have hb2_lo : 0 ≤ (((N₀ + k - 1 : ℝ)) / ((N₀ + k : ℝ) ^ 3)) *
      ∫ ω, ‖X k ω - moment1 N₀ t x ω (t (k - 1))‖ ^ 2 ∂P := by
    have hnum_nn : 0 ≤ (N₀ + k - 1 : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      linarith [show (0 : ℝ) ≤ (N₀ : ℝ) by positivity]
    exact mul_nonneg (div_nonneg hnum_nn (by positivity))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  set C₁ : ℝ := ‖(∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • m‖ ^ 2 + (N₀ : ℝ) ^ 2 * σ ^ 2
  set C₂ : ℝ := 2 * σ ^ 2 + ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2
  have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC1_cube_le_sq : C₁ / ((N₀ + k : ℝ) ^ 3) ≤ C₁ / ((N₀ + k : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_left hC1_nn (sq_pos_of_pos hNpos) ?_
    calc (N₀ + k : ℝ) ^ 2 = (N₀ + k : ℝ) ^ 2 * 1 := by ring
      _ ≤ (N₀ + k : ℝ) ^ 2 * (N₀ + k : ℝ) :=
          mul_le_mul_of_nonneg_left hN_ge1 (sq_nonneg _)
      _ = (N₀ + k : ℝ) ^ 3 := by ring
  have hsplit :
      (1 / (N₀ + k : ℝ)) *
        (coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k)) =
      (coeffC N₀ k / (N₀ + k : ℝ)) * σ ^ 2 -
        (1 / (N₀ + k : ℝ)) * ODE.leftLimAt (expectedVariance P N₀ t x) (t k) := by
    ring
  have hC_sum : C₁ / ((N₀ + k : ℝ) ^ 2) + C₂ / ((N₀ + k : ℝ) ^ 2) = C / ((N₀ + k : ℝ) ^ 2) := by
    dsimp [C, C₁, C₂]
    ring
  rw [hjump_int, hsplit]
  refine ⟨by linarith, by linarith⟩

/-- **Proposition 2 (, Section 3.2, lines 155–159).**
For any classical solution of `\eqref{eq:main}`–`\eqref{eq:IC}` with i.i.d. incoming opinions of
mean $m$ and scalar variance $\sigma^2 > 0$, the expected empirical variance
$y(s) := \mathbb{E}[\mathcal{V}(\{x(s)\})]$ satisfies:
1. right-continuity at every arrival node $t_k$ ($k \ge 0$),
2. existence of left-hand limits at every arrival node $t_{k+1}$ ($k \ge 0$),
3. differentiability on $(t_k, t_{k+1})$ with $\dot{y}(s) \le -\psi_* y(s)$
   (`\eqref{eq:Variance_dissipation}`),
4. existence of a constant $C \ge 0$ independent of $k$ such that for every $k \ge 1$,
   $$\frac{1}{N_0 + k}\bigl(c_k \sigma^2 - y(t_k^-)\bigr)
     \le \Delta_j y(t_k)
     \le \frac{1}{N_0 + k}\bigl(c_k \sigma^2 - y(t_k^-)\bigr) + \frac{C}{(N_0 + k)^2}$$
   (`\eqref{eq:Upper_Lower_bound}`), with $c_k \to 1$ as $k \to \infty$. -/
theorem proposition_2 {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) :
    (∀ k : ℕ, ContinuousWithinAt (expectedVariance P N₀ t x) (Set.Ici (t k)) (t k)) ∧
    (∀ k : ℕ, ∃ L : ℝ, Tendsto (expectedVariance P N₀ t x) (𝓝[<] (t (k + 1))) (𝓝 L)) ∧
    (∀ k : ℕ, ∀ s ∈ Set.Ioo (t k) (t (k + 1)),
      DifferentiableAt ℝ (expectedVariance P N₀ t x) s ∧
        deriv (expectedVariance P N₀ t x) s ≤ -ψ_min * expectedVariance P N₀ t x s) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      (1 / (N₀ + k : ℝ)) *
          (coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k)) ≤
        ODE.jumpAt (expectedVariance P N₀ t x) (t k) ∧
      ODE.jumpAt (expectedVariance P N₀ t x) (t k) ≤
        (1 / (N₀ + k : ℝ)) *
          (coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k)) +
            C / ((N₀ + k : ℝ) ^ 2)) ∧
    Tendsto (coeffC N₀) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_, ?_, tendsto_coeffC_one N₀⟩
  · exact fun k ↦ continuousWithinAt_expectedVariance_Ici hN₀ ht hψ hx hx_meas hX k
  · intro k
    exact ⟨∫ ω, ODE.leftLimAt (varianceFunctional N₀ t x ω) (t (k + 1)) ∂P,
      tendsto_expectedVariance_nhdsLT hN₀ ht hψ hx hx_meas hX (Nat.le_add_left 1 k)⟩
  · intro k s hs
    exact ⟨differentiableAt_expectedVariance hN₀ ht hψ hx hx_meas hX k hs,
      deriv_expectedVariance_le_neg_mul hN₀ ht hψ hx hx_meas hX k hs⟩
  · let C : ℝ :=
      (‖(∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • m‖ ^ 2 + (N₀ : ℝ) ^ 2 * σ ^ 2) +
        (2 * σ ^ 2 + ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2)
    refine ⟨C, by dsimp [C]; positivity, fun k hk ↦ ?_⟩
    exact jumpAt_expectedVariance_bounds hN₀ ht hψ hx hx_meas hX hk

end Proposition2

end Papers.arxiv_2311_11774
