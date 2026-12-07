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

public import Papers.arxiv_2311_11774.Variance
public import PaperLib.Analysis.SpecialFunctions.Dawson
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# Consensus Threshold Theorems and Algebraic Convergence Rates

Main asymptotic results for the continuous-time symmetric consensus model with discrete
population arrivals and i.i.d. incoming opinions in Sections 2 and 4 of Ioannis Markou, *A simple
consensus model for an increasing population of agents with i.i.d incoming opinions*
(`arXiv:2311.11774`), formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11774.lemma_1`: upper impulsive Grönwall inequality on grid nodes and
  interior intervals together with global asymptotic vanishing.
* `Papers.arxiv_2311_11774.remark_1`: reverse (lower) impulsive Grönwall inequality from a tail
  index $N_0$ (Remark 1).
* `Papers.arxiv_2311_11774.theorem_1_sufficient`, `Papers.arxiv_2311_11774.theorem_1_necessary`,
  `Papers.arxiv_2311_11774.theorem_1`: sharp threshold conditions `\eqref{eq:condition1}` (`(C1)`)
  and `\eqref{eq:condition2}` (`(C2)`) for mean-variance consensus.
* `Papers.arxiv_2311_11774.initial_population_eq_one_of_floor_exp`,
  `Papers.arxiv_2311_11774.arrival_time_eq_log_rpow_of_floor_exp`,
  `Papers.arxiv_2311_11774.harmonicExpSum_eq_logPowHarmonicSum`: arrival-time and kernel-sum
  identification for stretched-exponential population growth $N(s) = \lfloor e^{s^\alpha} \rfloor$.
* `Papers.arxiv_2311_11774.theorem_2_iff`, `Papers.arxiv_2311_11774.theorem_2_rate`:
  sub-exponential threshold $\alpha < 1$ and algebraic $O(s^{-\beta})$ convergence rate for every
  $\beta < 1 - \alpha$ (Theorem 2).
* `Papers.arxiv_2311_11774.exists_nondegenerate_consensus_model`: concrete 1D consensus witness
  on the infinite coin-flip product space `(ℕ → Bool)` with i.i.d. Rademacher arrivals and
  constant interaction weight $\psi \equiv 1$, jointly satisfying all hypotheses of Theorem 1.

## Source correspondence

Compiled source:
`A_discrete_Opinion_model_for_increasing_population.tex`
(`arXiv:2311.11774`, Section 2  lines 103–112 and Section 4
 lines 197–230):
-  (lines 200–208): `lemma_1`.
- Section 4, Remark 1 (line 210): `remark_1`.
-  (lines 103–106, Proof lines 212–216): `theorem_1_sufficient`,
  `theorem_1_necessary`, `theorem_1`.
- Section 2, Theorem 2 (lines 110–112, Proof lines 218–230): `theorem_2_iff`, `theorem_2_rate`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2311_11774

/-! ### 1. Impulsive Grönwall Comparison (Lemma 1 and Remark 1) -/

section ImpulsiveComparison

/-- **Lemma 1 (, Section 4).**
For a nonnegative right-continuous function $y : \mathbb{R} \to [0, \infty)$ with $y(0) = y_0$,
differentiable on each $(t_n, t_{n+1})$ with $y'(s) \le -\lambda y(s)$ ($\lambda > 0$) and jump
discontinuities bounded by $|\Delta_j y(t_n)| \le g(n)$ for $n \ge 1$:
1. $y(t_n) \le y_0 e^{-\lambda (t_n - t_0)} + \sum_{k=1}^n g(k) e^{-\lambda (t_n - t_k)}$
   for every $n \ge 1$;
2. $y(s) \le y_0 e^{-\lambda (s - t_0)} + \sum_{k=1}^n g(k) e^{-\lambda (s - t_k)}$
   for every $s \in [t_n, t_{n+1})$;
3. if $\sum_{k=1}^n g(k) e^{-\lambda (t_n - t_k)} \to 0$ as $n \to \infty$, then
   $y(s) \to 0$ as $s \to +\infty$. -/
theorem lemma_1 {t g : ℕ → ℝ} {y : ℝ → ℝ} {y₀ lam : ℝ}
    (ht : ODE.IsImpulsiveGrid t) (hlam : 0 < lam)
    (hy_nn : ∀ s ≥ 0, 0 ≤ y s) (hy₀ : y 0 = y₀)
    (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hjump : ∀ n ≥ 1, |ODE.jumpAt y (t n)| ≤ g n) :
    (∀ n : ℕ, 1 ≤ n →
      y (t n) ≤ y₀ * Real.exp (-lam * (t n - t 0)) +
        ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k))) ∧
    (∀ n : ℕ, ∀ s ∈ Set.Ico (t n) (t (n + 1)),
      y s ≤ y₀ * Real.exp (-lam * (s - t 0)) +
        ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (s - t k))) ∧
    (Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k)))
      atTop (𝓝 0) → Tendsto y atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    simpa [hy₀] using ODE.impulsive_gronwall_le_grid_of_abs_jump ht hy_nn hcont hderiv hjump n
  · intro n s hs
    simpa [hy₀] using
      ODE.impulsive_gronwall_le_of_mem_Ico_of_abs_jump ht hy_nn hcont hderiv hjump hs
  · intro hsum
    exact ODE.tendsto_zero_of_impulsive_gronwall_of_abs_jump ht hlam hy_nn hcont hderiv hjump hsum

/-- **Remark 1 (Section 4).**
Reverse (lower) impulsive Grönwall inequality from a starting grid index $N_0$: if $y$ is
right-continuous at $t_n$, admits left limits at $t_{n+1}$, satisfies $y'(s) \ge -\lambda y(s)$ on
$(t_n, t_{n+1})$ for $n \ge N_0$, and has jumps $\Delta_j y(t_k) \ge g(k)$ for $k \ge N_0 + 1$,
then the reverse impulsive exponential bounds hold on grid nodes $t_n$ ($n \ge N_0$) and on
intervals $[t_n, t_{n+1})$. -/
theorem remark_1 {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ} {N₀ : ℕ}
    (ht : ODE.IsImpulsiveGrid t)
    (hcont : ∀ n ≥ N₀, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hlim : ∀ n ≥ N₀, ∃ L, Tendsto y (𝓝[<] (t (n + 1))) (𝓝 L))
    (hderiv : ∀ n ≥ N₀, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s)
    (hjump : ∀ k ≥ N₀ + 1, g k ≤ ODE.jumpAt y (t k)) :
    (∀ n ≥ N₀,
      y (t N₀) * Real.exp (-lam * (t n - t N₀)) +
        ∑ k ∈ Finset.Icc (N₀ + 1) n, g k * Real.exp (-lam * (t n - t k)) ≤ y (t n)) ∧
    (∀ n ≥ N₀, ∀ s ∈ Set.Ico (t n) (t (n + 1)),
      y (t N₀) * Real.exp (-lam * (s - t N₀)) +
        ∑ k ∈ Finset.Icc (N₀ + 1) n, g k * Real.exp (-lam * (s - t k)) ≤ y s) :=
  ⟨fun _ hn ↦ ODE.impulsive_gronwall_ge_grid_from ht hcont hlim hderiv hjump hn,
   fun _ hn _ hs ↦ ODE.impulsive_gronwall_ge_of_mem_Ico_from ht hcont hlim hderiv hjump hn hs⟩

end ImpulsiveComparison

/-! ### 2. Sharp Threshold Conditions `(C1)` and `(C2)` (Theorem 1) -/

section Theorem1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Bias-variance expectation identity for $s \ge 0$:
$$\mathbb{E}\!\left[\frac{1}{N(s)} \sum_{j=1}^{N(s)} \|x_j(s) - m\|^2\right]
  = \mathbb{E}[\mathcal{V}(\{x(s)\})] + \mathbb{E}\!\left[\|m_1(s) - m\|^2\right].$$ -/
theorem integral_meanSquareErrorToMean_eq_expectedVariance_add {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, meanSquareErrorToMean N₀ t x m ω s ∂P =
      expectedVariance P N₀ t x s + ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P := by
  have hint_V : Integrable (fun ω ↦ varianceFunctional N₀ t x ω s) P :=
    integrable_varianceFunctional hN₀ ht hψ hx hx_meas hX hs
  have hint_m1 : Integrable (fun ω ↦ ‖moment1 N₀ t x ω s - m‖ ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖moment1 N₀ t x ω s - m‖ ^ 2) P :=
      (((measurable_moment1 hx_meas hs).sub measurable_const).norm.pow_const
        2).aestronglyMeasurable
    refine (integrable_meanSquareErrorToMean hN₀ ht hψ hx hx_meas hX hs).mono'
      hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      meanSquareErrorToMean_eq_varianceFunctional_add hN₀ t x m ω s]
    linarith [varianceFunctional_nonneg N₀ t x ω s]
  have hfun : (fun ω ↦ meanSquareErrorToMean N₀ t x m ω s) =
      fun ω ↦ varianceFunctional N₀ t x ω s + ‖moment1 N₀ t x ω s - m‖ ^ 2 :=
    funext fun ω ↦ meanSquareErrorToMean_eq_varianceFunctional_add hN₀ t x m ω s
  rw [hfun, integral_add hint_V hint_m1, expectedVariance_def]

/-- Mean-variance convergence to $m$ is equivalent to vanishing of the expected empirical
variance $\mathbb{E}[\mathcal{V}(\{x(s)\})] \to 0$ as $s \to +\infty$. -/
theorem convergesInMeanVariance_iff_tendsto_expectedVariance {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) :
    ConvergesInMeanVariance P N₀ t x m ↔
      Tendsto (expectedVariance P N₀ t x) atTop (𝓝 0) := by
  have hm1_zero : Tendsto (fun s : ℝ ↦ ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_integral_moment1_sub_mean_sq_zero hN₀ ht hx hX
  constructor
  · intro hconv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
      (Eventually.of_forall fun s ↦ expectedVariance_nonneg P N₀ t x s) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [integral_meanSquareErrorToMean_eq_expectedVariance_add hN₀ ht hψ hx hx_meas hX hs]
    linarith [show 0 ≤ ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P from
      integral_nonneg fun _ ↦ sq_nonneg _]
  · intro hV_zero
    have hsum : Tendsto
        (fun s : ℝ ↦ expectedVariance P N₀ t x s + ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P)
        atTop (𝓝 0) := by
      simpa only [add_zero] using hV_zero.add hm1_zero
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (integral_meanSquareErrorToMean_eq_expectedVariance_add hN₀ ht hψ hx hx_meas hX hs).symm

private lemma leftLimAt_expectedVariance_nonneg {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ ODE.leftLimAt (expectedVariance P N₀ t x) (t k) := by
  have hlim := tendsto_expectedVariance_nhdsLT hN₀ ht hψ hx hx_meas hX hk
  rw [← leftLimAt_expectedVariance_eq hN₀ ht hψ hx hx_meas hX hk] at hlim
  exact ge_of_tendsto' hlim fun s ↦ expectedVariance_nonneg P N₀ t x s

private noncomputable def jumpBoundConst (N₀ : ℕ) (x₀ : ℕ → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : ℝ :=
  (‖(∑ j ∈ Finset.Icc 1 N₀, x₀ j) - (N₀ : ℝ) • m‖ ^ 2 + (N₀ : ℝ) ^ 2 * σ ^ 2) +
    (2 * σ ^ 2 + ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2)

private lemma jumpAt_expectedVariance_le_const_div {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {k : ℕ} (hk : 1 ≤ k) :
    ODE.jumpAt (expectedVariance P N₀ t x) (t k) ≤
      (σ ^ 2 + jumpBoundConst N₀ x₀ m σ) * (1 / (k : ℝ)) := by
  have hb := (jumpAt_expectedVariance_bounds hN₀ ht hψ hx hx_meas hX hk).2
  have hlim_nn := leftLimAt_expectedVariance_nonneg hN₀ ht hψ hx hx_meas hX hk
  have hc_le := coeffC_le_one N₀ k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN_ge1 : (1 : ℝ) ≤ (N₀ + k : ℝ) := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN₀
    linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hN_ge_k : (k : ℝ) ≤ (N₀ + k : ℝ) := by linarith [show (0 : ℝ) ≤ (N₀ : ℝ) by positivity]
  have hNsq_ge_k : (k : ℝ) ≤ (N₀ + k : ℝ) ^ 2 := by nlinarith
  have hC_nn : 0 ≤ jumpBoundConst N₀ x₀ m σ := by dsimp [jumpBoundConst]; positivity
  have hterm1 :
      (1 / (N₀ + k : ℝ)) *
          (coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k)) ≤
        σ ^ 2 * (1 / (k : ℝ)) := by
    have hnum : coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k) ≤ σ ^ 2 := by
      nlinarith [sq_nonneg σ]
    calc (1 / (N₀ + k : ℝ)) *
            (coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k))
        ≤ (1 / (N₀ + k : ℝ)) * σ ^ 2 :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ ≤ (1 / (k : ℝ)) * σ ^ 2 :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hk_pos hN_ge_k) (sq_nonneg σ)
      _ = σ ^ 2 * (1 / (k : ℝ)) := by ring
  have hterm2 :
      jumpBoundConst N₀ x₀ m σ / ((N₀ + k : ℝ) ^ 2) ≤
        jumpBoundConst N₀ x₀ m σ * (1 / (k : ℝ)) := by
    rw [div_eq_mul_inv, one_div]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hk_pos hNsq_ge_k) hC_nn
  change ODE.jumpAt (expectedVariance P N₀ t x) (t k) ≤
      (1 / (N₀ + k : ℝ)) *
        (coeffC N₀ k * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t k)) +
      jumpBoundConst N₀ x₀ m σ / ((N₀ + k : ℝ) ^ 2) at hb
  linarith

private lemma expectedVariance_le_of_mem_Ico {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (t n) (t (n + 1))) :
    expectedVariance P N₀ t x s ≤
      expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * (s - t 0)) +
        (σ ^ 2 + jumpBoundConst N₀ x₀ m σ) * ODE.harmonicExpSum ψ_min t n := by
  have hgron := ODE.impulsive_gronwall_le_of_mem_Ico ht
    (fun u _ ↦ expectedVariance_nonneg P N₀ t x u)
    (continuousWithinAt_expectedVariance_Ici hN₀ ht hψ hx hx_meas hX)
    (fun k u hu ↦ ⟨differentiableAt_expectedVariance hN₀ ht hψ hx hx_meas hX k hu,
      deriv_expectedVariance_le_neg_mul hN₀ ht hψ hx hx_meas hX k hu⟩)
    (fun k hk ↦ jumpAt_expectedVariance_le_const_div hN₀ ht hψ hx hx_meas hX hk) hs
  have hC_nn : 0 ≤ σ ^ 2 + jumpBoundConst N₀ x₀ m σ := by dsimp [jumpBoundConst]; positivity
  have hsum_le :
      (∑ k ∈ Finset.Icc 1 n,
          ((σ ^ 2 + jumpBoundConst N₀ x₀ m σ) * (1 / (k : ℝ))) * Real.exp (-ψ_min * (s - t k))) ≤
        (σ ^ 2 + jumpBoundConst N₀ x₀ m σ) * ODE.harmonicExpSum ψ_min t n := by
    rw [ODE.harmonicExpSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hexp_le : Real.exp (-ψ_min * (s - t k)) ≤ Real.exp (-ψ_min * (t n - t k)) := by
      rw [Real.exp_le_exp]
      nlinarith [hψ.1, hs.1]
    calc ((σ ^ 2 + jumpBoundConst N₀ x₀ m σ) * (1 / (k : ℝ))) * Real.exp (-ψ_min * (s - t k))
        = (σ ^ 2 + jumpBoundConst N₀ x₀ m σ) * ((1 / (k : ℝ)) * Real.exp (-ψ_min * (s - t k))) := by
            ring
      _ ≤ (σ ^ 2 + jumpBoundConst N₀ x₀ m σ) *
            ((1 / (k : ℝ)) * Real.exp (-ψ_min * (t n - t k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hC_nn
  linarith

/-- **Theorem 1 — Sufficiency (, `\eqref{eq:condition1}`).**
If condition `(C1)` holds, i.e.,
$\sum_{k=1}^n \frac{1}{k} e^{-\psi_*(t_n - t_k)} \to 0$ as $n \to \infty$, then the opinion
process converges in the mean-variance sense to $m$. -/
theorem theorem_1_sufficient {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (hC1 : ConditionC1 ψ_min t) :
    ConvergesInMeanVariance P N₀ t x m := by
  rw [convergesInMeanVariance_iff_tendsto_expectedVariance hN₀ ht hψ hx hx_meas hX]
  let A : ℝ := σ ^ 2 + jumpBoundConst N₀ x₀ m σ
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (A * (1 / (k : ℝ))) * Real.exp (-ψ_min * (t n - t k)))
      atTop (𝓝 0) := by
    have heq :
        (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (A * (1 / (k : ℝ))) * Real.exp (-ψ_min * (t n - t k))) =
          fun n : ℕ ↦ A * ODE.harmonicExpSum ψ_min t n := by
      ext n
      rw [ODE.harmonicExpSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    simpa only [mul_zero] using hC1.const_mul A
  exact ODE.tendsto_zero_of_impulsive_gronwall ht hψ.1
    (fun u _ ↦ expectedVariance_nonneg P N₀ t x u)
    (continuousWithinAt_expectedVariance_Ici hN₀ ht hψ hx hx_meas hX)
    (fun k u hu ↦ ⟨differentiableAt_expectedVariance hN₀ ht hψ hx hx_meas hX k hu,
      deriv_expectedVariance_le_neg_mul hN₀ ht hψ hx hx_meas hX k hu⟩)
    (fun k hk ↦ jumpAt_expectedVariance_le_const_div hN₀ ht hψ hx hx_meas hX hk)
    hsum

/-- **Theorem 1 — Necessity (, `\eqref{eq:condition2}`).**
If condition `(C2)` holds, i.e.,
$\limsup_{n \to \infty} \sum_{k=1}^n \frac{1}{k} e^{-\psi_M(t_n - t_k)} > 0$, then mean-variance
convergence to $m$ fails. -/
theorem theorem_1_necessary {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (hC2 : ConditionC2 ψ_max t) :
    ¬ ConvergesInMeanVariance P N₀ t x m := by
  intro hconv
  have hy_zero : Tendsto (expectedVariance P N₀ t x) atTop (𝓝 0) :=
    (convergesInMeanVariance_iff_tendsto_expectedVariance hN₀ ht hψ hx hx_meas hX).mp hconv
  have hψ_max_pos : 0 < ψ_max := hψ.1.trans_le ((hψ.2.1 0 le_rfl).1.trans (hψ.2.1 0 le_rfl).2)
  have hnot_max : ¬ Tendsto (ODE.harmonicExpSum ψ_max t) atTop (𝓝 0) :=
    (ODE.pos_limsup_ereal_harmonicExpSum_iff_not_tendsto_zero ψ_max t).mp hC2
  have hnot_two_max : ¬ Tendsto (ODE.harmonicExpSum (2 * ψ_max) t) atTop (𝓝 0) :=
    fun h2 ↦ hnot_max
      ((ODE.tendsto_harmonicExpSum_zero_iff ht.monotone ht.tendsto_atTop hψ_max_pos
        (by linarith : 0 < 2 * ψ_max)).mpr h2)
  have hσ_pos : 0 < σ := hX.1
  let ε : ℝ := σ ^ 2 / 4
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hy_grid : Tendsto (fun n : ℕ ↦ expectedVariance P N₀ t x (t n)) atTop (𝓝 0) :=
    hy_zero.comp ht.tendsto_atTop
  have hev_y : ∀ᶠ n : ℕ in atTop, expectedVariance P N₀ t x (t n) < ε :=
    hy_grid.eventually (gt_mem_nhds hε_pos)
  have hev_c : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ coeffC N₀ n :=
    (tendsto_coeffC_one N₀).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev_y.and hev_c)
  let c₀ : ℝ := σ ^ 2 / (4 * ((N₀ : ℝ) + 1))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hjump_tail : ∀ k ≥ M₀ + 1,
      c₀ * (1 / (k : ℝ)) ≤ ODE.jumpAt (expectedVariance P N₀ t x) (t k) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hp_ge : M₀ ≤ p := by omega
    have hlim_p := tendsto_expectedVariance_nhdsLT hN₀ ht hψ hx hx_meas hX hk1
    have hlim_le : ODE.leftLimAt (expectedVariance P N₀ t x) (t (p + 1)) ≤
        expectedVariance P N₀ t x (t p) * Real.exp (-ψ_min * (t (p + 1) - t p)) := by
      rw [ODE.leftLimAt_eq_of_tendsto hlim_p]
      exact ODE.le_mul_exp_of_deriv_le_tendsto_nhdsLT (ht.lt_succ p)
        (continuousWithinAt_expectedVariance_Ici hN₀ ht hψ hx hx_meas hX p)
        (fun s hs ↦ ⟨differentiableAt_expectedVariance hN₀ ht hψ hx hx_meas hX p hs,
          deriv_expectedVariance_le_neg_mul hN₀ ht hψ hx hx_meas hX p hs⟩)
        hlim_p
    have hexp_le1 : Real.exp (-ψ_min * (t (p + 1) - t p)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hψ.1, ht.lt_succ p])
    have hlim_lt : ODE.leftLimAt (expectedVariance P N₀ t x) (t (p + 1)) < ε := by
      have hp_nn : 0 ≤ expectedVariance P N₀ t x (t p) := expectedVariance_nonneg P N₀ t x (t p)
      have h1 : expectedVariance P N₀ t x (t p) * Real.exp (-ψ_min * (t (p + 1) - t p)) ≤
          expectedVariance P N₀ t x (t p) := by nlinarith
      linarith [(hM₀ p hp_ge).1]
    have hc_ge : 1 / 2 ≤ coeffC N₀ (p + 1) := (hM₀ (p + 1) (by omega)).2
    have hdiff_ge : σ ^ 2 / 4 ≤
        coeffC N₀ (p + 1) * σ ^ 2 - ODE.leftLimAt (expectedVariance P N₀ t x) (t (p + 1)) := by
      dsimp [ε] at hlim_lt
      nlinarith [sq_nonneg σ]
    have hN_le : (N₀ + (p + 1 : ℕ) : ℝ) ≤ ((N₀ : ℝ) + 1) * ((p + 1 : ℕ) : ℝ) := by
      have hp1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hk1
      have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN₀
      nlinarith
    have hinv_ge : 1 / (((N₀ : ℝ) + 1) * ((p + 1 : ℕ) : ℝ)) ≤ 1 / (N₀ + (p + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hN_le
    have hlb := (jumpAt_expectedVariance_bounds hN₀ ht hψ hx hx_meas hX hk1).1
    calc c₀ * (1 / ((p + 1 : ℕ) : ℝ))
        = (1 / (((N₀ : ℝ) + 1) * ((p + 1 : ℕ) : ℝ))) * (σ ^ 2 / 4) := by
            dsimp [c₀]; push_cast; field_simp
      _ ≤ (1 / (N₀ + (p + 1 : ℕ) : ℝ)) *
            (coeffC N₀ (p + 1) * σ ^ 2 -
              ODE.leftLimAt (expectedVariance P N₀ t x) (t (p + 1))) :=
          mul_le_mul hinv_ge hdiff_ge (by positivity) (by positivity)
      _ ≤ ODE.jumpAt (expectedVariance P N₀ t x) (t (p + 1)) := hlb
  have hlow := (remark_1 (lam := 2 * ψ_max) ht
    (fun n _ ↦ continuousWithinAt_expectedVariance_Ici hN₀ ht hψ hx hx_meas hX n)
    (fun n _ ↦ ⟨∫ ω, ODE.leftLimAt (varianceFunctional N₀ t x ω) (t (n + 1)) ∂P,
      tendsto_expectedVariance_nhdsLT hN₀ ht hψ hx hx_meas hX (Nat.le_add_left 1 n)⟩)
    (fun n _ s hs ↦ ⟨differentiableAt_expectedVariance hN₀ ht hψ hx hx_meas hX n hs,
      by linarith [deriv_expectedVariance_ge_neg_two_mul hN₀ ht hψ hx hx_meas hX n hs]⟩)
    hjump_tail).1
  apply hnot_two_max
  have htail_zero : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (M₀ + 1) n, (1 / (k : ℝ)) * Real.exp (-2 * ψ_max * (t n - t k)))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
      (by simpa only [zero_div] using hy_grid.div_const c₀)
    filter_upwards [eventually_ge_atTop M₀] with n hn
    have h1 := hlow n hn
    have hhead_nn : 0 ≤ expectedVariance P N₀ t x (t M₀) * Real.exp (-2 * ψ_max * (t n - t M₀)) :=
      mul_nonneg (expectedVariance_nonneg P N₀ t x (t M₀)) (Real.exp_pos _).le
    have hsum_eq :
        (∑ k ∈ Finset.Icc (M₀ + 1) n,
            (c₀ * (1 / (k : ℝ))) * Real.exp (-(2 * ψ_max) * (t n - t k))) =
          c₀ * ∑ k ∈ Finset.Icc (M₀ + 1) n,
            (1 / (k : ℝ)) * Real.exp (-2 * ψ_max * (t n - t k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by simp only [neg_mul]; ring
    rw [hsum_eq] at h1
    rw [le_div_iff₀ hc₀_pos]
    simp only [neg_mul] at h1 hhead_nn ⊢
    linarith
  have hhead_zero := ODE.tendsto_harmonicExpSum_head_zero
    (by linarith : 0 < 2 * ψ_max) ht.tendsto_atTop M₀
  have htot : Tendsto
      (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 M₀, (1 / (k : ℝ)) * Real.exp (-(2 * ψ_max) * (t n - t k))) +
          ∑ k ∈ Finset.Icc (M₀ + 1) n, (1 / (k : ℝ)) * Real.exp (-2 * ψ_max * (t n - t k)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hhead_zero.add htail_zero
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop M₀] with n hn
  rw [ODE.harmonicExpSum_split hn]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ by ring_nf

/-- **Theorem 1 (, Section 2).**
Under the standing model assumptions, `(C1)` is sufficient for mean-variance consensus to $m$,
whereas `(C2)` implies failure of mean-variance consensus. -/
theorem theorem_1 {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) :
    (ConditionC1 ψ_min t → ConvergesInMeanVariance P N₀ t x m) ∧
    (ConditionC2 ψ_max t → ¬ ConvergesInMeanVariance P N₀ t x m) :=
  ⟨theorem_1_sufficient hN₀ ht hψ hx hx_meas hX,
   theorem_1_necessary hN₀ ht hψ hx hx_meas hX⟩

end Theorem1

/-! ### 3. Stretched-Exponential Population Growth and Algebraic Rate (Theorem 2) -/

section Theorem2

/-- Under $N(s) = \lfloor e^{s^\alpha} \rfloor$ for all $s \ge 0$ ($\alpha > 0$) on an impulsive
grid, the initial population at $t_0 = 0$ is $N_0 = 1$. -/
theorem initial_population_eq_one_of_floor_exp {N₀ : ℕ} {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {α : ℝ} (hα : 0 < α)
    (hpop : ∀ s : ℝ, 0 ≤ s → population N₀ t s = ⌊Real.exp (s ^ α)⌋₊) :
    N₀ = 1 := by
  have h0 : population N₀ t 0 = N₀ := by
    simpa [ht.zero] using population_grid (N₀ := N₀) ht 0
  rw [hpop 0 le_rfl, Real.zero_rpow hα.ne', Real.exp_zero, Nat.floor_one] at h0
  exact h0.symm

/-- Under $N(s) = \lfloor e^{s^\alpha} \rfloor$ for all $s \ge 0$ ($\alpha > 0$) on an impulsive
grid, every arrival time satisfies $t_j = (\log(1 + j))^{1 / \alpha}$. -/
theorem arrival_time_eq_log_rpow_of_floor_exp {N₀ : ℕ} {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {α : ℝ} (hα : 0 < α)
    (hpop : ∀ s : ℝ, 0 ≤ s → population N₀ t s = ⌊Real.exp (s ^ α)⌋₊) (j : ℕ) :
    t j = (Real.log (1 + j : ℝ)) ^ (1 / α) := by
  have hN₀ : N₀ = 1 := initial_population_eq_one_of_floor_exp ht hα hpop
  have hp_pos : 0 < 1 / α := one_div_pos.mpr hα
  cases j with
  | zero =>
    rw [ht.zero, Nat.cast_zero, add_zero, Real.log_one, Real.zero_rpow hp_pos.ne']
  | succ m =>
    have hgrid_pop : population N₀ t (t (m + 1)) = m + 2 := by
      rw [population_grid ht (m + 1), hN₀]
      omega
    have hfloor_ge := (Nat.floor_eq_iff (Real.exp_nonneg _)).mp
      ((hpop (t (m + 1)) (ht.nonneg (m + 1))).symm.trans hgrid_pop)
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (1 + ((m + 1 : ℕ) : ℝ)) ≤ (t (m + 1)) ^ α := by
      have hcast : ((m + 2 : ℕ) : ℝ) = 1 + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [← hcast, ← Real.log_exp ((t (m + 1)) ^ α)]
      exact Real.log_le_log hm2_pos hfloor_ge.1
    have hlt_open : ∀ s ∈ Set.Ioo (t m) (t (m + 1)),
        s ^ α ≤ Real.log (1 + ((m + 1 : ℕ) : ℝ)) := by
      intro s hs
      have hs0 : 0 ≤ s := (ht.nonneg m).trans hs.1.le
      have hpop_s : population N₀ t s = m + 1 := by
        rw [population_eq_of_mem_Ico ht ⟨hs.1.le, hs.2⟩, hN₀]
        omega
      have hfloor_s := (Nat.floor_eq_iff (Real.exp_nonneg _)).mp
        ((hpop s hs0).symm.trans hpop_s)
      have hexp_lt : Real.exp (s ^ α) < 1 + ((m + 1 : ℕ) : ℝ) := by
        have hcast : ((m + 1 : ℕ) : ℝ) + 1 = 1 + ((m + 1 : ℕ) : ℝ) := by ring
        linarith [hfloor_s.2]
      rw [← Real.log_exp (s ^ α)]
      exact (Real.log_lt_log (Real.exp_pos _) hexp_lt).le
    have htend_rpow : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[<] (t (m + 1)))
        (𝓝 ((t (m + 1)) ^ α)) :=
      ((Real.continuous_rpow_const hα.le).tendsto (t (m + 1))).mono_left nhdsWithin_le_nhds
    have hrpow_le : (t (m + 1)) ^ α ≤ Real.log (1 + ((m + 1 : ℕ) : ℝ)) :=
      le_of_tendsto htend_rpow
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT (ht.lt_succ m)) hlt_open)
    have hrpow_eq : (t (m + 1)) ^ α = Real.log (1 + ((m + 1 : ℕ) : ℝ)) :=
      le_antisymm hrpow_le hlog_le
    calc t (m + 1)
        = ((t (m + 1)) ^ α) ^ α⁻¹ := (Real.rpow_rpow_inv (ht.nonneg (m + 1)) hα.ne').symm
      _ = ((t (m + 1)) ^ α) ^ (1 / α) := by rw [one_div]
      _ = (Real.log (1 + ((m + 1 : ℕ) : ℝ))) ^ (1 / α) := by rw [hrpow_eq]

/-- Identification of the harmonic-exponential kernel sum with `Real.logPowHarmonicSum`
under $N(s) = \lfloor e^{s^\alpha} \rfloor$. -/
theorem harmonicExpSum_eq_logPowHarmonicSum {N₀ : ℕ} {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {α : ℝ} (hα : 0 < α)
    (hpop : ∀ s : ℝ, 0 ≤ s → population N₀ t s = ⌊Real.exp (s ^ α)⌋₊)
    (lam : ℝ) (n : ℕ) :
    ODE.harmonicExpSum lam t n = Real.logPowHarmonicSum lam (1 / α) n := by
  rw [ODE.harmonicExpSum_def, Real.logPowHarmonicSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [arrival_time_eq_log_rpow_of_floor_exp ht hα hpop n,
    arrival_time_eq_log_rpow_of_floor_exp ht hα hpop k,
    add_comm (1 : ℝ) (n : ℝ), add_comm (1 : ℝ) (k : ℝ)]

section Asymptotics

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Theorem 2 — Sub-exponential Threshold (, Section 2).**
Under the standing model assumptions, if $N(s) = \lfloor e^{s^\alpha} \rfloor$ for all $s \ge 0$
with $\alpha > 0$, then mean-variance convergence to $m$ holds if and only if $\alpha < 1$. -/
theorem theorem_2_iff {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ α : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (hα : 0 < α)
    (hpop : ∀ s : ℝ, 0 ≤ s → population N₀ t s = ⌊Real.exp (s ^ α)⌋₊) :
    ConvergesInMeanVariance P N₀ t x m ↔ α < 1 := by
  have hψ_max_pos : 0 < ψ_max := hψ.1.trans_le ((hψ.2.1 0 le_rfl).1.trans (hψ.2.1 0 le_rfl).2)
  have hp_pos : 0 < 1 / α := one_div_pos.mpr hα
  constructor
  · intro hconv
    by_contra hnot
    have hα1 : 1 ≤ α := not_lt.mp hnot
    have hp1 : 1 / α ≤ 1 := (div_le_one hα).mpr hα1
    have hpos_lim := Real.pos_limsup_ereal_logPowHarmonicSum_of_le_one hψ_max_pos hp_pos hp1
    have hC2 : ConditionC2 ψ_max t := by
      change (0 : EReal) <
        Filter.limsup (fun n : ℕ ↦ (ODE.harmonicExpSum ψ_max t n : EReal)) atTop
      simpa only [harmonicExpSum_eq_logPowHarmonicSum ht hα hpop ψ_max] using hpos_lim
    exact theorem_1_necessary hN₀ ht hψ hx hx_meas hX hC2 hconv
  · intro hα1
    have hp1 : 1 < 1 / α := (one_lt_div hα).mpr hα1
    have hlim := Real.tendsto_logPowHarmonicSum_zero_of_one_lt hψ.1 hp1
    have hC1 : ConditionC1 ψ_min t := by
      change Tendsto (fun n : ℕ ↦ ODE.harmonicExpSum ψ_min t n) atTop (𝓝 0)
      simpa only [harmonicExpSum_eq_logPowHarmonicSum ht hα hpop ψ_min] using hlim
    exact theorem_1_sufficient hN₀ ht hψ hx hx_meas hX hC1

private lemma time_le_two_rpow_mul_log_rpow {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (1 + ((n + 1 : ℕ) : ℝ))) ^ p ≤
      (2 : ℝ) ^ p * (Real.log ((n : ℝ) + 1)) ^ p := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have harg_le : 1 + ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith
  have hlog_le : Real.log (1 + ((n + 1 : ℕ) : ℝ)) ≤ 2 * Real.log ((n : ℝ) + 1) := by
    calc Real.log (1 + ((n + 1 : ℕ) : ℝ))
        ≤ Real.log (((n : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) harg_le
      _ = 2 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  have hlog_nn : 0 ≤ Real.log (1 + ((n + 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity])
  calc (Real.log (1 + ((n + 1 : ℕ) : ℝ))) ^ p
      ≤ (2 * Real.log ((n : ℝ) + 1)) ^ p := Real.rpow_le_rpow hlog_nn hlog_le hp.le
    _ = (2 : ℝ) ^ p * (Real.log ((n : ℝ) + 1)) ^ p :=
        Real.mul_rpow zero_le_two hlog_pos.le

private lemma s_rpow_le_const_mul_log_rpow {α β : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hlo : (Real.log ((n : ℝ) + 1)) ^ (1 / α) ≤ s)
    (hhi : s ≤ (Real.log (1 + ((n + 1 : ℕ) : ℝ))) ^ (1 / α)) :
    s ^ β ≤ max (((2 : ℝ) ^ (1 / α)) ^ β) 1 * (Real.log ((n : ℝ) + 1)) ^ (β / α) := by
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hbase_pos : 0 < (Real.log ((n : ℝ) + 1)) ^ (1 / α) := Real.rpow_pos_of_pos hlog_pos _
  have hs_pos : 0 < s := hbase_pos.trans_le hlo
  have hpow_id : ((Real.log ((n : ℝ) + 1)) ^ (1 / α)) ^ β =
      (Real.log ((n : ℝ) + 1)) ^ (β / α) := by
    rw [← Real.rpow_mul hlog_pos.le]
    congr 1
    ring
  rcases le_or_gt 0 β with hβ | hβ
  · have hs_ub : s ≤ (2 : ℝ) ^ (1 / α) * (Real.log ((n : ℝ) + 1)) ^ (1 / α) :=
      hhi.trans (time_le_two_rpow_mul_log_rpow hp hn)
    calc s ^ β
        ≤ ((2 : ℝ) ^ (1 / α) * (Real.log ((n : ℝ) + 1)) ^ (1 / α)) ^ β :=
          Real.rpow_le_rpow hs_pos.le hs_ub hβ
      _ = ((2 : ℝ) ^ (1 / α)) ^ β * ((Real.log ((n : ℝ) + 1)) ^ (1 / α)) ^ β :=
          Real.mul_rpow (by positivity) hbase_pos.le
      _ ≤ max (((2 : ℝ) ^ (1 / α)) ^ β) 1 * (Real.log ((n : ℝ) + 1)) ^ (β / α) := by
          rw [hpow_id]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlog_pos.le _)
  · calc s ^ β
        ≤ ((Real.log ((n : ℝ) + 1)) ^ (1 / α)) ^ β :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hlo hβ.le
      _ = 1 * (Real.log ((n : ℝ) + 1)) ^ (β / α) := by rw [one_mul, hpow_id]
      _ ≤ max (((2 : ℝ) ^ (1 / α)) ^ β) 1 * (Real.log ((n : ℝ) + 1)) ^ (β / α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlog_pos.le _)

/-- **Theorem 2 — Algebraic Convergence Rate (, Section 2).**
For $0 < \alpha < 1$ and $N(s) = \lfloor e^{s^\alpha} \rfloor$, for every $\beta < 1 - \alpha$
there exist $C > 0$ and $T_0 > 0$ such that for all $s \ge T_0$,
$$\mathbb{E}\!\left[\frac{1}{N(s)} \sum_{j=1}^{N(s)} \|x_j(s) - m\|^2\right] < C s^{-\beta}.$$ -/
theorem theorem_2_rate {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ α β : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) (hα0 : 0 < α) (hα1 : α < 1)
    (hpop : ∀ s : ℝ, 0 ≤ s → population N₀ t s = ⌊Real.exp (s ^ α)⌋₊)
    (hβ : β < 1 - α) :
    ∃ C > 0, ∃ T₀ > 0, ∀ s : ℝ, T₀ ≤ s →
      ∫ ω, meanSquareErrorToMean N₀ t x m ω s ∂P < C * s ^ (-β) := by
  let p : ℝ := 1 / α
  let β_star : ℝ := β / α
  have hp1 : 1 < p := (one_lt_div hα0).mpr hα1
  have hβ_star : β_star < p - 1 := by
    dsimp [β_star, p]
    rw [div_lt_iff₀ hα0]
    have hmul : (1 / α - 1) * α = 1 - α := by field_simp [hα0.ne']
    linarith
  let K₁ : ℝ := max (((2 : ℝ) ^ p) ^ β) 1
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let A_var : ℝ := σ ^ 2 + jumpBoundConst N₀ x₀ m σ
  have hA_var_nn : 0 ≤ A_var := by dsimp [A_var, jumpBoundConst]; positivity
  let A_m1 : ℝ := ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2 + σ ^ 2
  have hA_m1_nn : 0 ≤ A_m1 := by dsimp [A_m1]; positivity
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hterm1_zero : Tendsto
      (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ β_star * Real.logPowHarmonicSum ψ_min p n)
      atTop (𝓝 0) :=
    Real.tendsto_log_rpow_mul_logPowHarmonicSum_zero hψ.1 hp1 hβ_star
  have hterm2_zero : Tendsto
      (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ β_star / (n : ℝ)) atTop (𝓝 0) := by
    have hlog_exp : Tendsto
        (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ β_star / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β_star 1 zero_lt_one).comp
        htend_log
      refine h0.congr' ?_
      filter_upwards with n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [Function.comp_apply, neg_one_mul, Real.exp_neg, Real.exp_log hn_pos,
        div_eq_mul_inv]
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ div_nonneg
        (Real.rpow_nonneg
          (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])) _)
        (Nat.cast_nonneg n))
      ?_
      (by simpa only [mul_zero] using hlog_exp.const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have hnum_nn : 0 ≤ (Real.log ((n : ℝ) + 1)) ^ β_star :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])) _
    calc (Real.log ((n : ℝ) + 1)) ^ β_star / (n : ℝ)
        = 2 * ((Real.log ((n : ℝ) + 1)) ^ β_star / (2 * (n : ℝ))) := by ring
      _ ≤ 2 * ((Real.log ((n : ℝ) + 1)) ^ β_star / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hnum_nn (by positivity) h2n) zero_le_two
  let g_disc : ℕ → ℝ := fun n ↦
    K₁ * A_var * ((Real.log ((n : ℝ) + 1)) ^ β_star * Real.logPowHarmonicSum ψ_min p n) +
      K₁ * A_m1 * ((Real.log ((n : ℝ) + 1)) ^ β_star / (n : ℝ))
  have hg_disc_zero : Tendsto g_disc atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hterm1_zero.const_mul (K₁ * A_var)).add (hterm2_zero.const_mul (K₁ * A_m1))
  have hinit_zero : Tendsto
      (fun s : ℝ ↦ s ^ β * (expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s)))
      atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β ψ_min hψ.1).const_mul
      (expectedVariance P N₀ t x 0)
    rw [mul_zero] at h0
    refine h0.congr fun s ↦ ?_
    ring
  have htotal_zero : Tendsto
      (fun s : ℝ ↦
        s ^ β * (expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s)) +
          g_disc (ODE.stepIndex t s))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero] using
      hinit_zero.add (hg_disc_zero.comp (ODE.tendsto_stepIndex_atTop ht))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htotal_zero.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1, zero_lt_one, max (max 1 (t 1)) R₁, by positivity, fun s hs ↦ ?_⟩
  have hs_ge1 : 1 ≤ s := ((le_max_left 1 (t 1)).trans (le_max_left _ _)).trans hs
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge1
  have hs_ge_t1 : t 1 ≤ s := ((le_max_right 1 (t 1)).trans (le_max_left _ _)).trans hs
  have hs_ge_R1 : R₁ ≤ s := (le_max_right _ _).trans hs
  set n : ℕ := ODE.stepIndex t s
  have hmem : s ∈ Set.Ico (t n) (t (n + 1)) := ODE.mem_Ico_stepIndex ht hs_pos.le
  have hn1 : 1 ≤ n := by
    rw [← ODE.stepIndex_grid ht 1]
    exact ODE.monotoneOn_stepIndex ht (ht.nonneg 1) hs_pos.le hs_ge_t1
  have hlo_s : (Real.log ((n : ℝ) + 1)) ^ p ≤ s := by
    have ht_n := arrival_time_eq_log_rpow_of_floor_exp ht hα0 hpop n
    rw [add_comm (1 : ℝ) (n : ℝ)] at ht_n
    exact ht_n ▸ hmem.1
  have hhi_s : s ≤ (Real.log (1 + ((n + 1 : ℕ) : ℝ))) ^ p := by
    have ht_n1 := arrival_time_eq_log_rpow_of_floor_exp ht hα0 hpop (n + 1)
    exact hmem.2.le.trans ht_n1.le
  have hs_rpow_le : s ^ β ≤ K₁ * (Real.log ((n : ℝ) + 1)) ^ β_star :=
    s_rpow_le_const_mul_log_rpow hα0 hn1 hlo_s hhi_s
  have hV_le : expectedVariance P N₀ t x s ≤
      expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s) +
        A_var * Real.logPowHarmonicSum ψ_min p n := by
    have h1 := expectedVariance_le_of_mem_Ico hN₀ ht hψ hx hx_meas hX hmem
    rw [ht.zero, sub_zero, harmonicExpSum_eq_logPowHarmonicSum ht hα0 hpop ψ_min n] at h1
    exact h1
  have hm1_le : ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P ≤ A_m1 / (n : ℝ) := by
    rw [corollary_1_centered_sq hN₀ ht hx hX hmem]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hNk_ge_n : (n : ℝ) ≤ (N₀ + n : ℝ) := by linarith [show (0 : ℝ) ≤ (N₀ : ℝ) by positivity]
    have hnum_le : ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2 + (n : ℝ) * σ ^ 2 ≤
        (n : ℝ) * A_m1 := by
      dsimp [A_m1]
      nlinarith [sq_nonneg ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖]
    calc (‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2 + (n : ℝ) * σ ^ 2) / ((N₀ + n : ℝ) ^ 2)
        ≤ ((n : ℝ) * A_m1) / ((n : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hn_pos)
            (sq_le_sq.mpr (by rw [abs_of_pos hn_pos, abs_of_pos (by positivity)]; exact hNk_ge_n))
      _ = A_m1 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hsβ_pos : 0 < s ^ β := Real.rpow_pos_of_pos hs_pos β
  have hprod_lt :
      s ^ β * ∫ ω, meanSquareErrorToMean N₀ t x m ω s ∂P < 1 := by
    rw [integral_meanSquareErrorToMean_eq_expectedVariance_add hN₀ ht hψ hx hx_meas hX hs_pos.le]
    have hsum_ub : expectedVariance P N₀ t x s + ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P ≤
        expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s) +
          (A_var * Real.logPowHarmonicSum ψ_min p n + A_m1 / (n : ℝ)) := by
      linarith
    have hmul_ub :
        s ^ β * (expectedVariance P N₀ t x s + ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P) ≤
          s ^ β * (expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s)) + g_disc n := by
      calc s ^ β * (expectedVariance P N₀ t x s + ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P)
          ≤ s ^ β * (expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s) +
              (A_var * Real.logPowHarmonicSum ψ_min p n + A_m1 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_ub hsβ_pos.le
        _ = s ^ β * (expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s)) +
              s ^ β * (A_var * Real.logPowHarmonicSum ψ_min p n + A_m1 / (n : ℝ)) := by ring
        _ ≤ s ^ β * (expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s)) +
              (K₁ * (Real.log ((n : ℝ) + 1)) ^ β_star) *
                (A_var * Real.logPowHarmonicSum ψ_min p n + A_m1 / (n : ℝ)) :=
            add_le_add_right
              (mul_le_mul_of_nonneg_right hs_rpow_le
                (add_nonneg (mul_nonneg hA_var_nn (Real.logPowHarmonicSum_nonneg ψ_min p n))
                  (div_nonneg hA_m1_nn (Nat.cast_nonneg n)))) _
        _ = s ^ β * (expectedVariance P N₀ t x 0 * Real.exp (-ψ_min * s)) + g_disc n := by
            dsimp [g_disc]
            ring
    exact hmul_ub.trans_lt (hR₁ s hs_ge_R1)
  have hcancel : s ^ (-β) * (s ^ β * ∫ ω, meanSquareErrorToMean N₀ t x m ω s ∂P) =
      ∫ ω, meanSquareErrorToMean N₀ t x m ω s ∂P := by
    rw [← mul_assoc, ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  calc ∫ ω, meanSquareErrorToMean N₀ t x m ω s ∂P
      = s ^ (-β) * (s ^ β * ∫ ω, meanSquareErrorToMean N₀ t x m ω s ∂P) := hcancel.symm
    _ < s ^ (-β) * 1 :=
        mul_lt_mul_of_pos_left hprod_lt (Real.rpow_pos_of_pos hs_pos (-β))
    _ = 1 * s ^ (-β) := by ring

end Asymptotics

end Theorem2

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Fair Bernoulli coin-flip probability measure on `Bool`. -/
@[expose] noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional expansion of `fairCoinMeasure`. -/
theorem fairCoinMeasure_def :
    fairCoinMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false :=
  rfl

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1

private noncomputable def rademacherVec (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (if b then (1 : ℝ) else (-1 : ℝ))

private lemma measurable_rademacherVec : Measurable rademacherVec :=
  Measurable.of_discrete

private lemma norm_rademacherVec (b : Bool) : ‖rademacherVec b‖ = 1 := by
  cases b <;> simp [rademacherVec]

private lemma integral_rademacherVec : ∫ b, rademacherVec b ∂fairCoinMeasure = 0 := by
  have hdirac_t : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hdirac_f : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hint_b : Integrable rademacherVec (Measure.dirac true) :=
    Integrable.of_bound measurable_rademacherVec.aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ (norm_rademacherVec b).le)
  have hint_f : Integrable rademacherVec (Measure.dirac false) :=
    Integrable.of_bound measurable_rademacherVec.aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ (norm_rademacherVec b).le)
  rw [fairCoinMeasure, integral_add_measure (hint_b.smul_measure (by simp))
      (hint_f.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [rademacherVec]
  ext i
  fin_cases i
  simp

private lemma measurable_eval_bool (n : ℕ) : Measurable (fun ω : ℕ → Bool ↦ ω n) :=
  measurable_pi_apply n

private noncomputable def witnessIncoming (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 1) :=
  rademacherVec (ω (k - 1))

private noncomputable def witnessStepMean (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 1) :=
  (1 / (1 + k : ℝ)) • ∑ j ∈ Finset.Icc 1 k, witnessIncoming j ω

private noncomputable def witnessNode : ℕ → (ℕ → Bool) → ℕ → EuclideanSpace ℝ (Fin 1)
  | 0, _, _ => 0
  | k + 1, ω, i =>
    if i < 1 + (k + 1) then
      witnessStepMean k ω + Real.exp (-1) • (witnessNode k ω i - witnessStepMean k ω)
    else if i = 1 + (k + 1) then
      witnessIncoming (k + 1) ω
    else
      0

private noncomputable def witnessTrajectory (i : ℕ) (ω : ℕ → Bool) (s : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  if s < 0 then 0
  else
    let k : ℕ := Nat.floor s
    witnessStepMean k ω +
      Real.exp (-(s - (k : ℝ))) • (witnessNode k ω i - witnessStepMean k ω)

private lemma sum_witnessNode (k : ℕ) (ω : ℕ → Bool) :
    ∑ j ∈ Finset.Icc 1 (1 + k), witnessNode k ω j = ∑ j ∈ Finset.Icc 1 k, witnessIncoming j ω := by
  induction k with
  | zero => simp [witnessNode]
  | succ k ih =>
    have hsplit : ∑ j ∈ Finset.Icc 1 (1 + (k + 1)), witnessNode (k + 1) ω j =
        (∑ j ∈ Finset.Icc 1 (1 + k), witnessNode (k + 1) ω j) +
          witnessNode (k + 1) ω (1 + (k + 1)) := by
      have hsucc : 1 + (k + 1) = (1 + k) + 1 := by omega
      rw [hsucc, Finset.sum_Icc_succ_top (by omega)]
    rw [hsplit]
    have hhead : ∑ j ∈ Finset.Icc 1 (1 + k), witnessNode (k + 1) ω j =
        ∑ j ∈ Finset.Icc 1 k, witnessIncoming j ω := by
      have hcongr : ∑ j ∈ Finset.Icc 1 (1 + k), witnessNode (k + 1) ω j =
          ∑ j ∈ Finset.Icc 1 (1 + k),
            (witnessStepMean k ω + Real.exp (-1) • (witnessNode k ω j - witnessStepMean k ω)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < 1 + (k + 1) := by have := (Finset.mem_Icc.mp hj).2; omega
        simp [witnessNode, hj_lt]
      have hcard : ((Finset.Icc 1 (1 + k)).card : ℝ) = (1 + k : ℝ) := by
        simp [Nat.card_Icc, add_comm]
      have hM_mul : (1 + k : ℝ) • witnessStepMean k ω =
          ∑ j ∈ Finset.Icc 1 k, witnessIncoming j ω := by
        rw [witnessStepMean, smul_smul, mul_one_div_cancel (by positivity : (1 + k : ℝ) ≠ 0),
          one_smul]
      rw [hcongr, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, ih,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard, hM_mul, sub_self, smul_zero, add_zero]
    have hlast : witnessNode (k + 1) ω (1 + (k + 1)) = witnessIncoming (k + 1) ω := by
      simp [witnessNode]
    rw [hhead, hlast, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]

private lemma measurable_witnessStepMean (k : ℕ) : Measurable (witnessStepMean k) := by
  change Measurable fun ω : ℕ → Bool ↦
    (1 / (1 + k : ℝ)) • ∑ j ∈ Finset.Icc 1 k, rademacherVec (ω (j - 1))
  exact (Finset.measurable_sum _ fun j _ ↦
    measurable_rademacherVec.comp (measurable_eval_bool (j - 1))).const_smul (1 / (1 + k : ℝ))

private lemma measurable_witnessNode (k : ℕ) (i : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦ witnessNode k ω i) := by
  induction k generalizing i with
  | zero => simp only [witnessNode]; exact measurable_const
  | succ k ih =>
    simp only [witnessNode]
    split_ifs
    · exact (measurable_witnessStepMean k).add
        (((ih i).sub (measurable_witnessStepMean k)).const_smul (Real.exp (-1)))
    · exact measurable_rademacherVec.comp (measurable_eval_bool (k + 1 - 1))
    · exact measurable_const

/-- **Concrete Non-Degenerate Intended-Domain Witness.**
On the canonical infinite coin-flip product probability space `Ω := ℕ → Bool` equipped with the
infinite product of fair Bernoulli measures (`MeasureTheory.Measure.infinitePi`), the 1D
consensus system with $N_0 = 1$, $x_1^0 = 0$, arrival grid $t_n = n$, constant interaction weight
$\psi(r) = 1$ ($\psi_* = \psi_M = 1$), and i.i.d. Rademacher ($\pm 1$, $\sigma = 1$, $m = 0$)
incoming opinions admits an explicit closed-form classical solution satisfying all hypotheses of
Theorem 1 (`ODE.IsImpulsiveGrid`, `IsLipschitzBoundedWeight`, `IsClassicalSolution`,
`IsMeasurableOpinionProcess`, `HasIIDIncomingOpinions`, and `ConditionC1`), and therefore
converges in the mean-variance sense to $0$. -/
theorem exists_nondegenerate_consensus_model :
    ∃ (t : ℕ → ℝ) (ψ : ℝ → ℝ) (x₀ : ℕ → EuclideanSpace ℝ (Fin 1))
      (X : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1))
      (x : ℕ → (ℕ → Bool) → ℝ → EuclideanSpace ℝ (Fin 1)),
      let : IsProbabilityMeasure
          (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)) := by
        have := isProbabilityMeasure_fairCoinMeasure
        infer_instance
      ODE.IsImpulsiveGrid t ∧
      IsLipschitzBoundedWeight ψ 1 1 ∧
      IsClassicalSolution 1 t ψ x₀ X x ∧
      IsMeasurableOpinionProcess 1 t x ∧
      HasIIDIncomingOpinions (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure))
        X 0 1 ∧
      ConditionC1 1 t ∧
      ConvergesInMeanVariance (MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure))
        1 t x 0 := by
  have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let P : Measure (ℕ → Bool) := MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)
  let t : ℕ → ℝ := fun n ↦ (n : ℝ)
  let ψ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  let x₀ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  refine ⟨t, ψ, x₀, witnessIncoming, witnessTrajectory, ?_⟩
  have ht : ODE.IsImpulsiveGrid t := ODE.isImpulsiveGrid_natCast
  have hψ : IsLipschitzBoundedWeight ψ 1 1 :=
    ⟨zero_lt_one, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩⟩
  have hfloor_eq : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Ico (t k) (t (k + 1)) → Nat.floor s = k :=
    fun k s hs ↦ (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hs.1)).mpr
      ⟨hs.1, by simpa [t] using hs.2⟩
  have htraj_Ico : ∀ (k : ℕ) (i : ℕ) (ω : ℕ → Bool) {s : ℝ},
      s ∈ Set.Ico (t k) (t (k + 1)) →
      witnessTrajectory i ω s =
        witnessStepMean k ω +
          Real.exp (-(s - (k : ℝ))) • (witnessNode k ω i - witnessStepMean k ω) := by
    intro k i ω s hs
    have hs_nn : 0 ≤ s := (ht.nonneg k).trans hs.1
    simp [witnessTrajectory, not_lt.mpr hs_nn, hfloor_eq k hs]
  have hx : IsClassicalSolution 1 t ψ x₀ witnessIncoming witnessTrajectory := by
    intro ω
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j _
      rw [htraj_Ico 0 j ω ⟨le_rfl, ht.lt_succ 0⟩]
      simp [t, witnessNode, witnessStepMean, x₀]
    · intro k hk
      rw [population_grid ht k, htraj_Ico k (1 + k) ω ⟨le_rfl, ht.lt_succ k⟩]
      cases k with
      | zero => omega
      | succ m => simp [t, witnessNode]
    · intro k j hj
      let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦
        witnessStepMean k ω + Real.exp (-(s - (k : ℝ))) • (witnessNode k ω j - witnessStepMean k ω)
      have hf_cont : Continuous f := by fun_prop
      refine hf_cont.continuousOn.congr fun s hs ↦ ?_
      rcases hs.2.eq_or_lt with rfl | hlt
      · rw [htraj_Ico (k + 1) j ω ⟨le_rfl, ht.lt_succ (k + 1)⟩]
        have hj_lt : j < 1 + (k + 1) := by have := (Finset.mem_Icc.mp hj).2; omega
        simp [f, t, witnessNode, hj_lt]
      · exact htraj_Ico k j ω ⟨hs.1, hlt⟩
    · intro k s hs i hi
      have hpop : population 1 t s = 1 + k := population_eq_of_mem_Ico ht ⟨hs.1.le, hs.2⟩
      rw [hpop] at hi ⊢
      let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦
        witnessStepMean k ω + Real.exp (-(u - (k : ℝ))) • (witnessNode k ω i - witnessStepMean k ω)
      have hev : witnessTrajectory i ω =ᶠ[𝓝 s] f := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
        exact htraj_Ico k i ω ⟨hu.1.le, hu.2⟩
      have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - (k : ℝ))))
          (-Real.exp (-(s - (k : ℝ)))) s := by
        have hsub : HasDerivAt (fun u : ℝ ↦ -(u - (k : ℝ))) (-1) s :=
          ((hasDerivAt_id s).sub_const (k : ℝ)).neg
        simpa using hsub.exp
      have hd_f : HasDerivAt f
          ((-Real.exp (-(s - (k : ℝ)))) • (witnessNode k ω i - witnessStepMean k ω)) s := by
        simpa [f] using
          (hd_exp.smul_const (witnessNode k ω i - witnessStepMean k ω)).const_add
            (witnessStepMean k ω)
      have hsum_traj :
          ∑ j ∈ Finset.Icc 1 (1 + k), witnessTrajectory j ω s =
            (1 + k : ℝ) • witnessStepMean k ω := by
        have hcongr : ∑ j ∈ Finset.Icc 1 (1 + k), witnessTrajectory j ω s =
            ∑ j ∈ Finset.Icc 1 (1 + k),
              (witnessStepMean k ω +
                Real.exp (-(s - (k : ℝ))) • (witnessNode k ω j - witnessStepMean k ω)) :=
          Finset.sum_congr rfl fun j _ ↦ htraj_Ico k j ω ⟨hs.1.le, hs.2⟩
        have hcard : ((Finset.Icc 1 (1 + k)).card : ℝ) = (1 + k : ℝ) := by
          simp [Nat.card_Icc, add_comm]
        rw [hcongr, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
          sum_witnessNode k ω, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard]
        have hM_mul : (1 + k : ℝ) • witnessStepMean k ω =
            ∑ j ∈ Finset.Icc 1 k, witnessIncoming j ω := by
          rw [witnessStepMean, smul_smul, mul_one_div_cancel (by positivity : (1 + k : ℝ) ≠ 0),
            one_smul]
        rw [hM_mul, sub_self, smul_zero, add_zero]
      have hode_rhs :
          (1 / ((1 + k : ℕ) : ℝ)) •
              ∑ j ∈ Finset.Icc 1 (1 + k),
                ψ ‖witnessTrajectory j ω s - witnessTrajectory i ω s‖ •
                  (witnessTrajectory j ω s - witnessTrajectory i ω s) =
            (-Real.exp (-(s - (k : ℝ)))) • (witnessNode k ω i - witnessStepMean k ω) := by
        have hcard : ((Finset.Icc 1 (1 + k)).card : ℝ) = (1 + k : ℝ) := by
          simp [Nat.card_Icc, add_comm]
        have hsum_diff :
            ∑ j ∈ Finset.Icc 1 (1 + k),
              ψ ‖witnessTrajectory j ω s - witnessTrajectory i ω s‖ •
                (witnessTrajectory j ω s - witnessTrajectory i ω s) =
              (1 + k : ℝ) • (witnessStepMean k ω - witnessTrajectory i ω s) := by
          simp only [ψ, one_smul, Finset.sum_sub_distrib, hsum_traj, Finset.sum_const,
            ← Nat.cast_smul_eq_nsmul ℝ, hcard, ← smul_sub]
        have hcast : (((1 + k : ℕ) : ℝ)) = (1 + k : ℝ) := by push_cast; ring
        rw [hsum_diff, hcast, smul_smul, one_div_mul_cancel (by positivity : (1 + k : ℝ) ≠ 0),
          one_smul, htraj_Ico k i ω ⟨hs.1.le, hs.2⟩]
        simp only [sub_add_cancel_left, neg_smul]
      rw [hode_rhs]
      exact hd_f.congr_of_eventuallyEq hev
  have hx_meas : IsMeasurableOpinionProcess 1 t witnessTrajectory := by
    intro s hs j _
    simp only [witnessTrajectory, not_lt.mpr hs]
    set k : ℕ := Nat.floor s
    exact (measurable_witnessStepMean k).add
      (((measurable_witnessNode k j).sub (measurable_witnessStepMean k)).const_smul
        (Real.exp (-(s - (k : ℝ)))))
  have hX_meas : ∀ k : ℕ, 1 ≤ k → Measurable (witnessIncoming k) := fun k _ ↦
    measurable_rademacherVec.comp (measurable_eval_bool (k - 1))
  have hX_map : ∀ k : ℕ, 1 ≤ k → P.map (witnessIncoming k) = fairCoinMeasure.map rademacherVec := by
    intro k _
    have hcomp : witnessIncoming k = rademacherVec ∘ fun ω : ℕ → Bool ↦ ω (k - 1) := rfl
    rw [hcomp, ← Measure.map_map measurable_rademacherVec (measurable_eval_bool (k - 1))]
    dsimp [P]
    rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairCoinMeasure) (k - 1)]
  have hX : HasIIDIncomingOpinions P witnessIncoming 0 1 := by
    refine ⟨zero_lt_one, hX_meas, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      exact MemLp.of_bound (hX_meas k hk).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ (norm_rademacherVec (ω (k - 1))).le)
    · have hind := ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ fairCoinMeasure) (X := fun _ : ℕ ↦ rademacherVec)
        fun _ ↦ measurable_rademacherVec
      dsimp [P]
      exact hind
    · intro k hk
      rw [hX_map k hk, hX_map 1 le_rfl]
    · intro k hk
      rw [← integral_map (f := fun y ↦ y) (hX_meas k hk).aemeasurable aestronglyMeasurable_id,
        hX_map k hk,
        integral_map (f := fun y ↦ y) measurable_rademacherVec.aemeasurable aestronglyMeasurable_id]
      exact integral_rademacherVec
    · intro k hk
      have hmeas_k := hX_meas k hk
      have hmemLp_id : MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2
          (P.map (witnessIncoming k)) :=
        (memLp_map_measure_iff aestronglyMeasurable_id hmeas_k.aemeasurable).mpr
          (MemLp.of_bound hmeas_k.aestronglyMeasurable 1
            (Eventually.of_forall fun ω ↦ (norm_rademacherVec (ω (k - 1))).le))
      have hmean_map : ∫ y, y ∂(P.map (witnessIncoming k)) = 0 := by
        rw [integral_map (f := fun y ↦ y) hmeas_k.aemeasurable aestronglyMeasurable_id,
          ← integral_map (f := fun y ↦ y) hmeas_k.aemeasurable aestronglyMeasurable_id,
          hX_map k hk, integral_map (f := fun y ↦ y) measurable_rademacherVec.aemeasurable
            aestronglyMeasurable_id]
        exact integral_rademacherVec
      have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        (P.map (witnessIncoming k)) hmemLp_id 0
      rw [hmean_map, sub_zero, norm_zero, sq, zero_mul, zero_add] at hcov
      have hnorm_int : ∫ y, ‖y - 0‖ ^ 2 ∂(P.map (witnessIncoming k)) = 1 := by
        simp only [sub_zero]
        rw [integral_map hmeas_k.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
        have h1 : (fun ω : ℕ → Bool ↦ ‖witnessIncoming k ω‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
          ext ω; simp [witnessIncoming, norm_rademacherVec]
        rw [h1, integral_const, probReal_univ, one_smul]
      linarith
  have hC1 : ConditionC1 1 t := ODE.tendsto_harmonicExpSum_natCast
  exact ⟨ht, hψ, hx, hx_meas, hX, hC1,
    theorem_1_sufficient le_rfl ht hψ hx hx_meas hX hC1⟩

end Witness

end Papers.arxiv_2311_11774
