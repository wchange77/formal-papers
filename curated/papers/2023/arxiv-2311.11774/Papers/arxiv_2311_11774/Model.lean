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

public import PaperLib.Analysis.ODE.ImpulsiveGronwall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Consensus Model for an Increasing Population with i.i.d. Incoming Opinions

Core definitions, macroscopic moments, dissipation functional, variance functional, mean-variance
convergence, and standing hypotheses for the continuous-time opinion dynamics model with discrete
population arrivals studied in Ioannis Markou, *A simple consensus model for an increasing
population of agents with i.i.d incoming opinions* (`arXiv:2311.11774`).

## Main declarations

* `Papers.arxiv_2311_11774.population`: total agent count
  $N(s) = N_0 + \sum_{j=0}^\infty j \chi_{[t_j, t_{j+1})}(s)$ (`\eqref{eq:population}`).
* `Papers.arxiv_2311_11774.IsLipschitzBoundedWeight`: standing hypothesis on the symmetric
  interaction weight $\psi : [0, \infty) \to [\psi_*, \psi_M]$ with $0 < \psi_*$.
* `Papers.arxiv_2311_11774.IsClassicalSolution`: pathwise classical solution of the all-to-all
  opinion system (`\eqref{eq:main}`) with initial and arrival conditions (`\eqref{eq:IC}`) and
  continuity of pre-existing opinions across arrival times.
* `Papers.arxiv_2311_11774.IsMeasurableOpinionProcess`: measurability of the opinion trajectories
  $x_j(\cdot, s)$ for active agents $1 \le j \le N(s)$.
* `Papers.arxiv_2311_11774.HasIIDIncomingOpinions`: i.i.d. incoming opinion random vectors
  $\{X_k\}_{k \ge 1}$ in $\mathbb{R}^d$ with mean $m$ and scalar variance
  $\mathrm{Var}(X_k) = \mathrm{tr}(\mathrm{Cov}(X_k)) = \sigma^2 > 0$.
* `Papers.arxiv_2311_11774.moment0`, `Papers.arxiv_2311_11774.moment1`,
  `Papers.arxiv_2311_11774.moment2`: macroscopic population moments (`\eqref{eq:moments}`).
* `Papers.arxiv_2311_11774.dissipation`, `Papers.arxiv_2311_11774.varianceFunctional`:
  energy dissipation $D(s)$ and empirical opinion variance $\mathcal{V}(\{x(s)\})$
  (`\eqref{eq:Variance}`).
* `Papers.arxiv_2311_11774.meanSquareErrorToMean`,
  `Papers.arxiv_2311_11774.ConvergesInMeanVariance`: mean-variance convergence to $m$
  (Definition 1).
* `Papers.arxiv_2311_11774.ConditionC1`, `Papers.arxiv_2311_11774.ConditionC2`: sharp asymptotic
  growth conditions `\eqref{eq:condition1}` (`(C1)`) and `\eqref{eq:condition2}` (`(C2)`).
* `Papers.arxiv_2311_11774.varianceFunctional_eq_moment2_sub_norm_sq`,
  `Papers.arxiv_2311_11774.meanSquareErrorToMean_eq_varianceFunctional_add`,
  `Papers.arxiv_2311_11774.dissipation_le_neg_two_mul_variance`,
  `Papers.arxiv_2311_11774.dissipation_ge_neg_two_mul_variance`: algebraic variance,
  bias-variance, and dissipation bounds.

## Source correspondence

Compiled source:
`A_discrete_Opinion_model_for_increasing_population.tex`
(`arXiv:2311.11774`, Section 2  and Section 3 ):
- : `population`, `population_eq_add_stepIndex`, `population_eq_of_mem_Ico`.
- , : `IsLipschitzBoundedWeight`, `IsClassicalSolution`.
- Section 2, Definition 1 (line 99): `meanSquareErrorToMean`, `ConvergesInMeanVariance`.
- , : `ConditionC1`, `ConditionC2`.
- : `moment0`, `moment1`, `moment2`, `dissipation`.
- : `varianceFunctional`, `varianceFunctional_eq_moment2_sub_norm_sq`,
  `meanSquareErrorToMean_eq_varianceFunctional_add`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2311_11774

/-! ### 1. Population Function and Standing Model Hypotheses -/

section Definitions

variable {d : ℕ}

/-- Total interacting population at time $s$, defined by
$$N(s) := N_0 + \sum_{j=0}^\infty j \chi_{[t_j, t_{j+1})}(s)$$
(`\eqref{eq:population}`). -/
noncomputable def population (N₀ : ℕ) (t : ℕ → ℝ) (s : ℝ) : ℕ :=
  N₀ + ∑' j : ℕ, (Set.Ico (t j) (t (j + 1))).indicator (fun _ ↦ j) s

/-- Definitional expansion of `population`. -/
theorem population_def (N₀ : ℕ) (t : ℕ → ℝ) (s : ℝ) :
    population N₀ t s = N₀ + ∑' j : ℕ, (Set.Ico (t j) (t (j + 1))).indicator (fun _ ↦ j) s :=
  rfl

/-- On an impulsive grid and for `0 ≤ s`, `population N₀ t s` equals `N₀ + ODE.stepIndex t s`. -/
theorem population_eq_add_stepIndex {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) {s : ℝ}
    (hs : 0 ≤ s) : population N₀ t s = N₀ + ODE.stepIndex t s := by
  rw [population_def, ODE.tsum_indicator_Ico_eq_stepIndex ht hs]

/-- On the half-open arrival interval `[t k, t (k + 1))`, `population N₀ t s = N₀ + k`. -/
theorem population_eq_of_mem_Ico {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) {k : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (t k) (t (k + 1))) : population N₀ t s = N₀ + k := by
  have hs0 : 0 ≤ s := (ht.nonneg k).trans hs.1
  rw [population_eq_add_stepIndex ht hs0, (ODE.stepIndex_eq_iff ht hs0).mpr hs]

/-- At each arrival node `t k`, `population N₀ t (t k) = N₀ + k`. -/
theorem population_grid {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) (k : ℕ) :
    population N₀ t (t k) = N₀ + k :=
  population_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ k⟩

/-- For `1 ≤ N₀`, the population `population N₀ t s` is strictly positive for all `s`. -/
theorem population_pos {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ) (s : ℝ) :
    0 < population N₀ t s := by
  rw [population_def]
  omega

/-- The interaction weight $\psi : [0, \infty) \to [\psi_*, \psi_M]$ is Lipschitz on $[0, \infty)$
and bounded below and above by positive constants $0 < \psi_* \le \psi(r) \le \psi_M$. -/
def IsLipschitzBoundedWeight (ψ : ℝ → ℝ) (ψ_min ψ_max : ℝ) : Prop :=
  0 < ψ_min ∧ (∀ (r : ℝ), 0 ≤ r → ψ_min ≤ ψ r ∧ ψ r ≤ ψ_max) ∧
    ∃ (K : NNReal), LipschitzOnWith K ψ (Set.Ici (0 : ℝ))

/-- Definitional unfolding of `IsLipschitzBoundedWeight`. -/
theorem isLipschitzBoundedWeight_def (ψ : ℝ → ℝ) (ψ_min ψ_max : ℝ) :
    IsLipschitzBoundedWeight ψ ψ_min ψ_max =
      (0 < ψ_min ∧ (∀ (r : ℝ), 0 ≤ r → ψ_min ≤ ψ r ∧ ψ r ≤ ψ_max) ∧
        ∃ (K : NNReal), LipschitzOnWith K ψ (Set.Ici (0 : ℝ))) :=
  rfl

/-- Pathwise classical solution of the all-to-all opinion dynamics system (`\eqref{eq:main}`) with
initial and arrival conditions (`\eqref{eq:IC}`): on each closed interval $[t_k, t_{k+1}]$, existing
agents $1 \le j \le N_0 + k$ evolve continuously (so $x_j(t_{k+1}) = x_j(t_{k+1}^-)$) and
differentiably on $(t_k, t_{k+1})$ according to `\eqref{eq:main}`, while agent $N(t_k) = N_0 + k$
enters at time $t_k$ ($k \ge 1$) with opinion $X_k$. -/
def IsClassicalSolution {Ω : Type*} (N₀ : ℕ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ω : Ω,
    (∀ j ∈ Finset.Icc 1 N₀, x j ω (t 0) = x₀ j) ∧
    (∀ k : ℕ, 1 ≤ k → x (population N₀ t (t k)) ω (t k) = X k ω) ∧
    (∀ k : ℕ, ∀ j ∈ Finset.Icc 1 (N₀ + k), ContinuousOn (x j ω) (Set.Icc (t k) (t (k + 1)))) ∧
    (∀ k : ℕ, ∀ s ∈ Set.Ioo (t k) (t (k + 1)), ∀ i ∈ Finset.Icc 1 (population N₀ t s),
      HasDerivAt (x i ω)
        ((1 / (population N₀ t s : ℝ)) •
          ∑ j ∈ Finset.Icc 1 (population N₀ t s),
            ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)) s)

/-- Definitional unfolding of `IsClassicalSolution`. -/
theorem isClassicalSolution_def {Ω : Type*} (N₀ : ℕ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsClassicalSolution N₀ t ψ x₀ X x =
      ∀ ω : Ω,
        (∀ j ∈ Finset.Icc 1 N₀, x j ω (t 0) = x₀ j) ∧
        (∀ k : ℕ, 1 ≤ k → x (population N₀ t (t k)) ω (t k) = X k ω) ∧
        (∀ k : ℕ, ∀ j ∈ Finset.Icc 1 (N₀ + k), ContinuousOn (x j ω) (Set.Icc (t k) (t (k + 1)))) ∧
        (∀ k : ℕ, ∀ s ∈ Set.Ioo (t k) (t (k + 1)), ∀ i ∈ Finset.Icc 1 (population N₀ t s),
          HasDerivAt (x i ω)
            ((1 / (population N₀ t s : ℝ)) •
              ∑ j ∈ Finset.Icc 1 (population N₀ t s),
                ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)) s) :=
  rfl

/-- Measurability of the opinion stochastic process $x_j(\cdot, s)$ for every active agent
$1 \le j \le N(s)$ at every time $s \ge 0$. -/
def IsMeasurableOpinionProcess {Ω : Type*} [MeasurableSpace Ω] (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ j ∈ Finset.Icc 1 (population N₀ t s), Measurable (fun ω ↦ x j ω s)

/-- Definitional unfolding of `IsMeasurableOpinionProcess`. -/
theorem isMeasurableOpinionProcess_def {Ω : Type*} [MeasurableSpace Ω] (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsMeasurableOpinionProcess N₀ t x =
      ∀ s : ℝ, 0 ≤ s → ∀ j ∈ Finset.Icc 1 (population N₀ t s), Measurable (fun ω ↦ x j ω s) :=
  rfl

/-- Standing probabilistic hypothesis on the incoming opinion sequence $\{X_k\}_{k \ge 1}$:
the random vectors $X_k : \Omega \to \mathbb{R}^d$ ($k \ge 1$) are measurable, square-integrable,
mutually independent, identically distributed, with common mean $\mathbb{E}[X_k] = m$ and scalar
variance $\mathrm{Var}(X_k) = \mathrm{tr}(\mathrm{Cov}(X_k)) = \sigma^2 > 0$. -/
def HasIIDIncomingOpinions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Prop :=
  0 < σ ∧
  (∀ k : ℕ, 1 ≤ k → Measurable (X k)) ∧
  (∀ k : ℕ, 1 ≤ k → MemLp (X k) 2 P) ∧
  iIndepFun (fun k : ℕ ↦ X (k + 1)) P ∧
  (∀ k : ℕ, 1 ≤ k → P.map (X k) = P.map (X 1)) ∧
  (∀ k : ℕ, 1 ≤ k → (∫ ω, X k ω ∂P) = m) ∧
  (∀ k : ℕ, 1 ≤ k → Matrix.trace (TauCeti.covMatrix (P.map (X k))) = σ ^ 2)

/-- Definitional unfolding of `HasIIDIncomingOpinions`. -/
theorem hasIIDIncomingOpinions_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    HasIIDIncomingOpinions P X m σ =
      (0 < σ ∧
        (∀ k : ℕ, 1 ≤ k → Measurable (X k)) ∧
        (∀ k : ℕ, 1 ≤ k → MemLp (X k) 2 P) ∧
        iIndepFun (fun k : ℕ ↦ X (k + 1)) P ∧
        (∀ k : ℕ, 1 ≤ k → P.map (X k) = P.map (X 1)) ∧
        (∀ k : ℕ, 1 ≤ k → (∫ ω, X k ω ∂P) = m) ∧
        (∀ k : ℕ, 1 ≤ k → Matrix.trace (TauCeti.covMatrix (P.map (X k))) = σ ^ 2)) :=
  rfl

/-! ### 2. Macroscopic Moments, Dissipation, Variance Functional, and Convergence -/

/-- Zeroth empirical moment $m_0(s) := \frac{1}{N(s)} \sum_{j=1}^{N(s)} 1$
(`\eqref{eq:moments}`). -/
noncomputable def moment0 (N₀ : ℕ) (t : ℕ → ℝ) (s : ℝ) : ℝ :=
  (1 / (population N₀ t s : ℝ)) * ∑ _j ∈ Finset.Icc 1 (population N₀ t s), (1 : ℝ)

/-- First empirical moment $m_1(s) := \frac{1}{N(s)} \sum_{j=1}^{N(s)} x_j(s)$
(`\eqref{eq:moments}`). -/
noncomputable def moment1 {Ω : Type*} (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (population N₀ t s : ℝ)) • ∑ j ∈ Finset.Icc 1 (population N₀ t s), x j ω s

/-- Second empirical moment $m_2(s) := \frac{1}{N(s)} \sum_{j=1}^{N(s)} \|x_j(s)\|^2$
(`\eqref{eq:moments}`). -/
noncomputable def moment2 {Ω : Type*} (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) : ℝ :=
  (1 / (population N₀ t s : ℝ)) * ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s‖ ^ 2

/-- Energy dissipation functional
$$D(s) := -\frac{1}{N(s)^2} \sum_{i=1}^{N(s)} \sum_{j=1}^{N(s)}
  \psi(\|x_j(s) - x_i(s)\|) \|x_j(s) - x_i(s)\|^2$$
(Section 3.1, line 121). -/
noncomputable def dissipation {Ω : Type*} (N₀ : ℕ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) : ℝ :=
  -(1 / ((population N₀ t s : ℝ) ^ 2)) *
    ∑ i ∈ Finset.Icc 1 (population N₀ t s), ∑ j ∈ Finset.Icc 1 (population N₀ t s),
      ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2

/-- Empirical opinion variance functional
$$\mathcal{V}(\{x(s)\}) := \frac{1}{N(s)} \sum_{j=1}^{N(s)} \|x_j(s) - m_1(s)\|^2$$
(`\eqref{eq:Variance}`). -/
noncomputable def varianceFunctional {Ω : Type*} (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) : ℝ :=
  (1 / (population N₀ t s : ℝ)) *
    ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2

/-- Empirical mean-square distance to the target average $m$,
$$\frac{1}{N(s)} \sum_{j=1}^{N(s)} \|x_j(s) - m\|^2$$
(Definition 1, line 99). -/
noncomputable def meanSquareErrorToMean {Ω : Type*} (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : ℝ) : ℝ :=
  (1 / (population N₀ t s : ℝ)) *
    ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s - m‖ ^ 2

/-- Definition 1 (line 99): convergence in the mean-variance sense to $m$, meaning
$$\lim_{s \to +\infty} \mathbb{E}\!\left[\frac{1}{N(s)} \sum_{j=1}^{N(s)} \|x_j(s) - m\|^2\right]
  = 0.$$ -/
def ConvergesInMeanVariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N₀ : ℕ) (t : ℕ → ℝ) (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) : Prop :=
  Tendsto (fun s : ℝ ↦ ∫ ω, meanSquareErrorToMean N₀ t x m ω s ∂P) atTop (𝓝 0)

/-- Sufficient growth condition `\eqref{eq:condition1}` (`(C1)`):
$$\lim_{n \to \infty} \sum_{k=1}^n \frac{1}{k} e^{-\psi_*(t_n - t_k)} = 0.$$ -/
def ConditionC1 (ψ_min : ℝ) (t : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ ODE.harmonicExpSum ψ_min t n) atTop (𝓝 0)

/-- Necessary-failure growth condition `\eqref{eq:condition2}` (`(C2)`):
$$\limsup_{n \to \infty} \sum_{k=1}^n \frac{1}{k} e^{-\psi_M(t_n - t_k)} > 0$$
in the extended reals $[-\infty, \infty]$. -/
def ConditionC2 (ψ_max : ℝ) (t : ℕ → ℝ) : Prop :=
  (0 : EReal) < Filter.limsup (fun n : ℕ ↦ (ODE.harmonicExpSum ψ_max t n : EReal)) atTop

end Definitions

/-! ### 3. Algebraic Moment, Variance, Bias-Variance, and Dissipation Identities -/

section Identities

variable {d : ℕ} {Ω : Type*}

/-- Definitional expansion of `moment0`. -/
theorem moment0_def (N₀ : ℕ) (t : ℕ → ℝ) (s : ℝ) :
    moment0 N₀ t s =
      (1 / (population N₀ t s : ℝ)) * ∑ _j ∈ Finset.Icc 1 (population N₀ t s), (1 : ℝ) :=
  rfl

/-- Definitional expansion of `moment1`. -/
theorem moment1_def (N₀ : ℕ) (t : ℕ → ℝ) (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : ℝ) :
    moment1 N₀ t x ω s =
      (1 / (population N₀ t s : ℝ)) • ∑ j ∈ Finset.Icc 1 (population N₀ t s), x j ω s :=
  rfl

/-- Definitional expansion of `moment2`. -/
theorem moment2_def (N₀ : ℕ) (t : ℕ → ℝ) (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : ℝ) :
    moment2 N₀ t x ω s =
      (1 / (population N₀ t s : ℝ)) * ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s‖ ^ 2 :=
  rfl

/-- Definitional expansion of `dissipation`. -/
theorem dissipation_def (N₀ : ℕ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    dissipation N₀ t ψ x ω s =
      -(1 / ((population N₀ t s : ℝ) ^ 2)) *
        ∑ i ∈ Finset.Icc 1 (population N₀ t s), ∑ j ∈ Finset.Icc 1 (population N₀ t s),
          ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2 :=
  rfl

/-- Definitional expansion of `varianceFunctional`. -/
theorem varianceFunctional_def (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    varianceFunctional N₀ t x ω s =
      (1 / (population N₀ t s : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2 :=
  rfl

/-- Definitional expansion of `meanSquareErrorToMean`. -/
theorem meanSquareErrorToMean_def (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : ℝ) :
    meanSquareErrorToMean N₀ t x m ω s =
      (1 / (population N₀ t s : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s - m‖ ^ 2 :=
  rfl

/-- Nonnegativity of `moment2`. -/
theorem moment2_nonneg (N₀ : ℕ) (t : ℕ → ℝ) (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : ℝ) : 0 ≤ moment2 N₀ t x ω s := by
  rw [moment2_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `varianceFunctional`. -/
theorem varianceFunctional_nonneg (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    0 ≤ varianceFunctional N₀ t x ω s := by
  rw [varianceFunctional_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `meanSquareErrorToMean`. -/
theorem meanSquareErrorToMean_nonneg (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : ℝ) : 0 ≤ meanSquareErrorToMean N₀ t x m ω s := by
  rw [meanSquareErrorToMean_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonpositivity of `dissipation` whenever `ψ r ≥ 0` for `r ≥ 0`. -/
theorem dissipation_nonpos {ψ : ℝ → ℝ} (hψ : ∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r) (N₀ : ℕ) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    dissipation N₀ t ψ x ω s ≤ 0 := by
  rw [dissipation_def]
  have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 (population N₀ t s), ∑ j ∈ Finset.Icc 1 (population N₀ t s),
      ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hψ _ (norm_nonneg _)) (sq_nonneg _)
  have hpre : -(1 / ((population N₀ t s : ℝ) ^ 2)) ≤ 0 :=
    neg_nonpos.mpr (one_div_nonneg.mpr (sq_nonneg _))
  nlinarith

/-- Parallel-axis identity for Euclidean averages: for any vector `c` and `1 ≤ N₀`,
$$\frac{1}{N(s)} \sum_{j=1}^{N(s)} \|x_j(s) - c\|^2 = \mathcal{V}(\{x(s)\}) + \|m_1(s) - c\|^2.$$ -/
theorem mean_norm_sub_sq_eq_varianceFunctional_add {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) :
    (1 / (population N₀ t s : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s - c‖ ^ 2 =
      varianceFunctional N₀ t x ω s + ‖moment1 N₀ t x ω s - c‖ ^ 2 := by
  set N : ℕ := population N₀ t s
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (population_pos hN₀ t s)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    simp [Nat.card_Icc]
  set m₁ : EuclideanSpace ℝ (Fin d) := moment1 N₀ t x ω s
  have hm₁_sum : ∑ j ∈ Finset.Icc 1 N, (x j ω s - m₁) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard]
    have hsmul : (N : ℝ) • m₁ = ∑ j ∈ Finset.Icc 1 N, x j ω s := by
      rw [show m₁ = (1 / (N : ℝ)) • ∑ j ∈ Finset.Icc 1 N, x j ω s from rfl,
        smul_smul, mul_one_div_cancel hNne, one_smul]
    rw [hsmul, sub_self]
  have hdecomp : ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - c‖ ^ 2 =
      (∑ j ∈ Finset.Icc 1 N, ‖x j ω s - m₁‖ ^ 2) + (N : ℝ) * ‖m₁ - c‖ ^ 2 := by
    have hterm : ∀ j ∈ Finset.Icc 1 N,
        ‖x j ω s - c‖ ^ 2 =
          ‖x j ω s - m₁‖ ^ 2 + 2 * ⟪x j ω s - m₁, m₁ - c⟫_ℝ + ‖m₁ - c‖ ^ 2 := by
      intro j _
      have heq : x j ω s - c = (x j ω s - m₁) + (m₁ - c) := (sub_add_sub_cancel _ _ _).symm
      rw [heq, norm_add_sq_real]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← sum_inner, hm₁_sum, inner_zero_left, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hdecomp, varianceFunctional_def]
  change (1 / (N : ℝ)) *
      ((∑ j ∈ Finset.Icc 1 N, ‖x j ω s - m₁‖ ^ 2) + (N : ℝ) * ‖m₁ - c‖ ^ 2) =
    (1 / (N : ℝ)) * (∑ j ∈ Finset.Icc 1 N, ‖x j ω s - m₁‖ ^ 2) + ‖m₁ - c‖ ^ 2
  field_simp [hNne]

/-- Algebraic variance identity $\mathcal{V}(\{x(s)\}) = m_2(s) - \|m_1(s)\|^2$ (Section 3.2,
line 162). -/
theorem varianceFunctional_eq_moment2_sub_norm_sq {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    varianceFunctional N₀ t x ω s = moment2 N₀ t x ω s - ‖moment1 N₀ t x ω s‖ ^ 2 := by
  have h0 := mean_norm_sub_sq_eq_varianceFunctional_add hN₀ t x ω s 0
  simp only [sub_zero] at h0
  rw [← moment2_def] at h0
  linarith

/-- Orthogonal bias-variance decomposition around the incoming mean $m$:
$$\frac{1}{N(s)} \sum_{j=1}^{N(s)} \|x_j(s) - m\|^2 = \mathcal{V}(\{x(s)\}) + \|m_1(s) - m\|^2.$$ -/
theorem meanSquareErrorToMean_eq_varianceFunctional_add {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : ℝ) :
    meanSquareErrorToMean N₀ t x m ω s =
      varianceFunctional N₀ t x ω s + ‖moment1 N₀ t x ω s - m‖ ^ 2 :=
  mean_norm_sub_sq_eq_varianceFunctional_add hN₀ t x ω s m

/-- Double-sum pairwise variance identity:
$$\sum_{i=1}^{N(s)} \sum_{j=1}^{N(s)} \|x_j(s) - x_i(s)\|^2
  = 2 N(s) \sum_{j=1}^{N(s)} \|x_j(s) - m_1(s)\|^2.$$ -/
theorem sum_sum_norm_sub_sq_eq_two_mul_population_mul_variance {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    ∑ i ∈ Finset.Icc 1 (population N₀ t s), ∑ j ∈ Finset.Icc 1 (population N₀ t s),
        ‖x j ω s - x i ω s‖ ^ 2 =
      2 * (population N₀ t s : ℝ) *
        ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2 := by
  set N : ℕ := population N₀ t s
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (population_pos hN₀ t s)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    simp [Nat.card_Icc]
  set m₁ : EuclideanSpace ℝ (Fin d) := moment1 N₀ t x ω s
  have hm₁_sum : ∑ j ∈ Finset.Icc 1 N, (x j ω s - m₁) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard]
    have hsmul : (N : ℝ) • m₁ = ∑ j ∈ Finset.Icc 1 N, x j ω s := by
      rw [show m₁ = (1 / (N : ℝ)) • ∑ j ∈ Finset.Icc 1 N, x j ω s from rfl,
        smul_smul, mul_one_div_cancel hNne, one_smul]
    rw [hsmul, sub_self]
  have hterm : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N,
      ‖x j ω s - x i ω s‖ ^ 2 =
        ‖x j ω s - m₁‖ ^ 2 - 2 * ⟪x j ω s - m₁, x i ω s - m₁⟫_ℝ + ‖x i ω s - m₁‖ ^ 2 := by
    intro i _ j _
    have heq : x j ω s - x i ω s = (x j ω s - m₁) - (x i ω s - m₁) :=
      (sub_sub_sub_cancel_right _ _ _).symm
    rw [heq, norm_sub_sq_real]
  calc
    ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - x i ω s‖ ^ 2
      = ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
          (‖x j ω s - m₁‖ ^ 2 - 2 * ⟪x j ω s - m₁, x i ω s - m₁⟫_ℝ + ‖x i ω s - m₁‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
    _ = ∑ i ∈ Finset.Icc 1 N,
          ((∑ j ∈ Finset.Icc 1 N, ‖x j ω s - m₁‖ ^ 2) -
            2 * ⟪∑ j ∈ Finset.Icc 1 N, (x j ω s - m₁), x i ω s - m₁⟫_ℝ +
            (N : ℝ) * ‖x i ω s - m₁‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
          Finset.sum_const, nsmul_eq_mul, hcard]
    _ = ∑ i ∈ Finset.Icc 1 N,
          ((∑ j ∈ Finset.Icc 1 N, ‖x j ω s - m₁‖ ^ 2) + (N : ℝ) * ‖x i ω s - m₁‖ ^ 2) := by
        simp [hm₁_sum]
    _ = 2 * (N : ℝ) * ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - m₁‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
        ring

/-- Upper dissipation bound $D(s) \le -2\psi_* \mathcal{V}(\{x(s)\}) \le
-\psi_* \mathcal{V}(\{x(s)\})$ for `0 < ψ_* ≤ ψ(r)` (`\eqref{eq:Variance_dissipation}`). -/
theorem dissipation_le_neg_two_mul_variance {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    dissipation N₀ t ψ x ω s ≤ -2 * ψ_min * varianceFunctional N₀ t x ω s := by
  set N : ℕ := population N₀ t s
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (population_pos hN₀ t s)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsum :
      ψ_min * (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - x i ω s‖ ^ 2) ≤
        ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
          ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hψ.2.1 _ (norm_nonneg _)).1 (sq_nonneg _)
  rw [sum_sum_norm_sub_sq_eq_two_mul_population_mul_variance hN₀ t x ω s] at hsum
  rw [dissipation_def, varianceFunctional_def]
  have hpre : 0 ≤ 1 / ((N : ℝ) ^ 2) := one_div_nonneg.mpr (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsum hpre
  have hid :
      (1 / ((N : ℝ) ^ 2)) *
          (ψ_min * (2 * (N : ℝ) * ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2)) =
        2 * ψ_min * ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2) := by
    field_simp [hNne]
  change -(1 / ((N : ℝ) ^ 2)) *
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2) ≤
    -2 * ψ_min * ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2)
  linarith

/-- One-factor upper dissipation bound $D(s) \le -\psi_* \mathcal{V}(\{x(s)\})$ used in
Proposition 2 (`\eqref{eq:Variance_dissipation}`). -/
theorem dissipation_le_neg_mul_variance {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    dissipation N₀ t ψ x ω s ≤ -ψ_min * varianceFunctional N₀ t x ω s := by
  have h1 := dissipation_le_neg_two_mul_variance hN₀ t hψ x ω s
  have hV := varianceFunctional_nonneg N₀ t x ω s
  nlinarith [hψ.1]

/-- Sharp lower dissipation bound $D(s) \ge -2\psi_M \mathcal{V}(\{x(s)\})$ for $\psi(r) \le \psi_M$
(Section 4, Proof of Theorem 1). -/
theorem dissipation_ge_neg_two_mul_variance {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) (s : ℝ) :
    -2 * ψ_max * varianceFunctional N₀ t x ω s ≤ dissipation N₀ t ψ x ω s := by
  set N : ℕ := population N₀ t s
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (population_pos hN₀ t s)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsum :
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
          ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2 ≤
        ψ_max * (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - x i ω s‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hψ.2.1 _ (norm_nonneg _)).2 (sq_nonneg _)
  rw [sum_sum_norm_sub_sq_eq_two_mul_population_mul_variance hN₀ t x ω s] at hsum
  rw [dissipation_def, varianceFunctional_def]
  have hpre : 0 ≤ 1 / ((N : ℝ) ^ 2) := one_div_nonneg.mpr (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsum hpre
  have hid :
      (1 / ((N : ℝ) ^ 2)) *
          (ψ_max * (2 * (N : ℝ) * ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2)) =
        2 * ψ_max * ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2) := by
    field_simp [hNne]
  change -2 * ψ_max * ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ‖x j ω s - moment1 N₀ t x ω s‖ ^ 2) ≤
    -(1 / ((N : ℝ) ^ 2)) *
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2)
  linarith

/-! ### 4. Second-Moment Bounds and Incoming-Opinion Moment Identities -/

section ProbabilityMoments

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For an i.i.d. incoming opinion sequence with mean $m$ and scalar variance $\sigma^2$, the
centered second moment satisfies $\mathbb{E}[\|X_k - m\|^2] = \sigma^2$ for every $k \ge 1$. -/
theorem integral_norm_sub_mean_sq_eq_sq {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖X k ω - m‖ ^ 2 ∂P = σ ^ 2 := by
  obtain ⟨_, hmeas, hmemLp, _, _, hmean, htrace⟩ := hX
  have hmeas_k : Measurable (X k) := hmeas k hk
  have hmemLp_id :
      MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map (X k)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas_k.aemeasurable).mpr (hmemLp k hk)
  have hmap_int : ∫ y, y ∂(P.map (X k)) = m := by
    rw [integral_map (f := fun y ↦ y) hmeas_k.aemeasurable aestronglyMeasurable_id]
    exact hmean k hk
  have hmap_norm : ∫ y, ‖y - m‖ ^ 2 ∂(P.map (X k)) = ∫ ω, ‖X k ω - m‖ ^ 2 ∂P :=
    integral_map hmeas_k.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (P.map (X k)) hmemLp_id m
  rw [hmap_norm, hmap_int, sub_self, norm_zero, sq, zero_mul, zero_add, htrace k hk] at hcov
  exact hcov

/-- Uncentered second moment $\mathbb{E}[\|X_k\|^2] = \|m\|^2 + \sigma^2$ for every $k \ge 1$. -/
theorem integral_norm_sq_eq_norm_mean_sq_add_sq {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖X k ω‖ ^ 2 ∂P = ‖m‖ ^ 2 + σ ^ 2 := by
  obtain ⟨_, hmeas, hmemLp, _, _, hmean, htrace⟩ := hX
  have hmeas_k : Measurable (X k) := hmeas k hk
  have hmemLp_id :
      MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map (X k)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas_k.aemeasurable).mpr (hmemLp k hk)
  have hmap_int : ∫ y, y ∂(P.map (X k)) = m := by
    rw [integral_map (f := fun y ↦ y) hmeas_k.aemeasurable aestronglyMeasurable_id]
    exact hmean k hk
  have hmap_norm : ∫ y, ‖y - 0‖ ^ 2 ∂(P.map (X k)) = ∫ ω, ‖X k ω‖ ^ 2 ∂P := by
    simp only [sub_zero]
    exact integral_map hmeas_k.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (P.map (X k)) hmemLp_id 0
  rw [hmap_norm, hmap_int, sub_zero, htrace k hk] at hcov
  exact hcov

/-- Expected inner product $\mathbb{E}[\langle X_k, v \rangle] = \langle m, v \rangle$ for any
deterministic vector $v \in \mathbb{R}^d$ and $k \ge 1$. -/
theorem integral_inner_left_eq {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {k : ℕ} (hk : 1 ≤ k) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪X k ω, v⟫_ℝ ∂P = ⟪m, v⟫_ℝ := by
  obtain ⟨_, _, hmemLp, _, _, hmean, _⟩ := hX
  have hint : Integrable (X k) P := (hmemLp k hk).integrable one_le_two
  have hcomm := (innerSLFlip ℝ v).integral_comp_comm hint
  change ∫ ω, innerSLFlip ℝ v (X k ω) ∂P = innerSLFlip ℝ v m
  rwa [hmean k hk] at hcomm

end ProbabilityMoments

end Identities

end Papers.arxiv_2311_11774
