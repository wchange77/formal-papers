module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Manuel Mazo, Aaron D. Ames,
   "Hierarchical Event-Triggered Systems: Safe Learning of Quasi-Optimal Deadline Policies",
   arXiv:2409.09812 (v1), https://arxiv.org/abs/2409.09812. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09812.EventTriggered
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimization Layer: Average and Discounted Inter-Event Times and Deadline Q-Learning

This module formalizes the resource-efficiency metrics of Section III (average inter-event time
AIET and discounted inter-event time DIET), the optimization-layer discrete-time control
abstraction and reward formulation of Section IV.B, and the discretized Bellman equations, greedy
deadline policy recovery, Q-learning update, and multi-action deadline update (Algorithm 1) of
Section IV.C of Ong, Mazo, and Ames (`arXiv:2409.09812v1`).

## Main declarations

- `Papers.arxiv_2409_09812.partialAIET`, `Papers.arxiv_2409_09812.averageInterEventTime`:
  finite-horizon empirical average and asymptotic average inter-event time (AIET)
  $\bar{\tau}(x_0) = \liminf_{s \to \infty} \frac{1}{s+1} \sum_{i=0}^s \tau_i$.
- `Papers.arxiv_2409_09812.partialDIET`, `Papers.arxiv_2409_09812.discountedInterEventTime`,
  `Papers.arxiv_2409_09812.policyDIET`: finite-horizon and infinite-horizon discounted
  inter-event time (DIET) $\bar{\tau}_\gamma(x_0) = \liminf_{s \to \infty} \sum_{i=0}^s \gamma^i
  r(x_i, \mathcal{D}(x_i))$ for $\gamma \in (0, 1)$.
- `Papers.arxiv_2409_09812.deadlineReward`, `Papers.arxiv_2409_09812.abstractedStep`,
  `Papers.arxiv_2409_09812.abstractedTrajectory`: single-step inter-event reward
  $r(x, \delta) = \min\{\tau_\Xi(x), \delta\}$ and discrete-time state transition
  $x_{i+1} = G(x_i, \delta_i)$.
- `Papers.arxiv_2409_09812.IsOptimalDeadlinePolicy`: optimal deadline policy specification for
  Problem 1 and Problem 2.
- `Papers.arxiv_2409_09812.greedy_trigger_improves_diet`: proof of Remark 1 showing that a less
  conservative (dominating) nominal triggering condition enlarges achievable inter-event rewards
  and preserves or improves optimal DIET.
- `Papers.arxiv_2409_09812.bellmanPolicyEval`, `Papers.arxiv_2409_09812.valueFromQ`,
  `Papers.arxiv_2409_09812.bellmanOptimalQ`, `Papers.arxiv_2409_09812.bellmanOptimalV`,
  `Papers.arxiv_2409_09812.IsGreedyDeadlinePolicy`: discretized MDP value functions, Bellman
  optimality equations, and greedy policy recovery $\tilde{\mathcal{D}}^*(\mathbf{x}) \in
  \mathrm{argmax}_{\delta \in \mathcal{A}} Q^*(\mathbf{x}, \delta)$.
- `Papers.arxiv_2409_09812.qLearningSingleUpdate`, `Papers.arxiv_2409_09812.algUpdateQ`:
  standard Q-learning update and Algorithm 1 multi-action deadline Q-update, together with
  `algUpdateQ_counterfactual_reward_exact` proving that every counterfactual action updated in
  Algorithm 1 receives its exact true reward $r(x(t_i), \delta')$ and trigger state.

## Source correspondence

- Equation (6) (`main.tex:253-255`): `partialAIET`, `averageInterEventTime`,
  `averageInterEventTime_bounds`
- Equation (7) & Problem 1 (`main.tex:258-265`): `partialDIET`, `discountedInterEventTime`,
  `discountedInterEventTime_eq_tsum`, `discountedInterEventTime_bounds`
- Remark 1 (`main.tex:315-318`): `greedy_trigger_reward_le`, `greedy_trigger_improves_diet`
- Equations (9)–(10) & Problem 2 (`main.tex:322-333`): `deadlineReward`, `abstractedStep`,
  `abstractedTrajectory`, `abstractedTrajectory_eq_deadlineEventState`,
  `deadlineEventTime_eq_sum_deadlineReward`, `IsOptimalDeadlinePolicy`
- Section IV.C & Equations (11)–(12) (`main.tex:348-365`): `bellmanPolicyEval`, `valueFromQ`,
  `bellmanOptimalQ`, `bellmanOptimalV`, `IsGreedyDeadlinePolicy`,
  `exists_isGreedyDeadlinePolicy`, `greedy_policy_bellman_optimal`, `qLearningSingleUpdate`
- Remark 2 (`main.tex:369-372`): `online_learning_episode_safe`
- Algorithm 1 (`main.tex:375-394`): `algUpdateQ`, `algUpdateQ_counterfactual_reward_exact`,
  `algUpdateQ_eq_singleUpdate_at_taken`
-/

public section

namespace Papers.arxiv_2409_09812

open Finset Filter

section InterEventMetrics

/-- Finite-horizon empirical average inter-event time
$\frac{1}{s+1} \sum_{i=0}^s \tau_i$ over the first $s + 1$ events. -/
noncomputable def partialAIET (τ : ℕ → ℝ) (s : ℕ) : ℝ :=
  ((s : ℝ) + 1)⁻¹ * ∑ i ∈ range (s + 1), τ i

/-- Asymptotic average inter-event time (AIET)
$\bar{\tau} = \liminf_{s \to \infty} \frac{1}{s+1} \sum_{i=0}^s \tau_i$. -/
noncomputable def averageInterEventTime (τ : ℕ → ℝ) : ℝ :=
  liminf (partialAIET τ) atTop

/-- If every inter-event duration satisfies $\underline{\tau} \le \tau_i \le \bar{\tau}_{\max}$,
then every finite-horizon average `partialAIET τ s` lies in
$[\underline{\tau}, \bar{\tau}_{\max}]$. -/
theorem partialAIET_bounds {τ : ℕ → ℝ} {τ_min τ_max : ℝ}
    (hmin : ∀ i : ℕ, τ_min ≤ τ i) (hmax : ∀ i : ℕ, τ i ≤ τ_max) (s : ℕ) :
    τ_min ≤ partialAIET τ s ∧ partialAIET τ s ≤ τ_max := by
  have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hs_ne : (s : ℝ) + 1 ≠ 0 := ne_of_gt hs_pos
  have hlow : ((s : ℝ) + 1) * τ_min ≤ ∑ i ∈ range (s + 1), τ i := by
    calc ((s : ℝ) + 1) * τ_min
        = ∑ _i ∈ range (s + 1), τ_min := by simp [Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ i ∈ range (s + 1), τ i := sum_le_sum (fun i _ ↦ hmin i)
  have hhigh : ∑ i ∈ range (s + 1), τ i ≤ ((s : ℝ) + 1) * τ_max := by
    calc ∑ i ∈ range (s + 1), τ i
        ≤ ∑ _i ∈ range (s + 1), τ_max := sum_le_sum (fun i _ ↦ hmax i)
      _ = ((s : ℝ) + 1) * τ_max := by simp [Nat.cast_add, Nat.cast_one]
  unfold partialAIET
  constructor
  · calc τ_min = ((s : ℝ) + 1)⁻¹ * (((s : ℝ) + 1) * τ_min) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
      _ ≤ ((s : ℝ) + 1)⁻¹ * ∑ i ∈ range (s + 1), τ i :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (le_of_lt hs_pos))
  · calc ((s : ℝ) + 1)⁻¹ * ∑ i ∈ range (s + 1), τ i
        ≤ ((s : ℝ) + 1)⁻¹ * (((s : ℝ) + 1) * τ_max) :=
          mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr (le_of_lt hs_pos))
      _ = τ_max := by rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]

/-- If every inter-event duration satisfies $\underline{\tau} \le \tau_i \le \bar{\tau}_{\max}$,
then the asymptotic average inter-event time (AIET) satisfies
$\underline{\tau} \le \bar{\tau} \le \bar{\tau}_{\max}$. -/
theorem averageInterEventTime_bounds {τ : ℕ → ℝ} {τ_min τ_max : ℝ}
    (hmin : ∀ i : ℕ, τ_min ≤ τ i) (hmax : ∀ i : ℕ, τ i ≤ τ_max) :
    τ_min ≤ averageInterEventTime τ ∧ averageInterEventTime τ ≤ τ_max := by
  unfold averageInterEventTime
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (partialAIET τ) :=
    ⟨τ_min, eventually_map.mpr (Eventually.of_forall (fun s ↦ (partialAIET_bounds hmin hmax s).1))⟩
  have hbdd_above : IsCoboundedUnder (· ≥ ·) atTop (partialAIET τ) :=
    isCoboundedUnder_ge_of_le atTop (fun s ↦ (partialAIET_bounds hmin hmax s).2)
  refine ⟨le_liminf_of_le hbdd_above (Eventually.of_forall
      (fun s ↦ (partialAIET_bounds hmin hmax s).1)),
    liminf_le_of_le hbdd_below (fun b hb ↦ ?_)⟩
  obtain ⟨s, hbs⟩ := hb.exists
  exact le_trans hbs (partialAIET_bounds hmin hmax s).2

/-- Finite-horizon discounted inter-event time $\sum_{i=0}^s \gamma^i \tau_i$ over the first
$s + 1$ events with discount factor $\gamma$. -/
noncomputable def partialDIET (γ : ℝ) (τ : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ range (s + 1), γ ^ i * τ i

/-- Discounted inter-event time (DIET)
$\bar{\tau}_\gamma = \liminf_{s \to \infty} \sum_{i=0}^s \gamma^i \tau_i$. -/
noncomputable def discountedInterEventTime (γ : ℝ) (τ : ℕ → ℝ) : ℝ :=
  liminf (partialDIET γ τ) atTop

/-- For $\gamma \in [0, 1)$ and bounded non-negative inter-event times
$0 \le \tau_i \le \bar{\tau}_{\max}$, the discounted series $\sum_{i=0}^\infty \gamma^i \tau_i$ is
summable. -/
theorem summable_discounted_interEventTime {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {τ : ℕ → ℝ} {τ_max : ℝ} (hmin : ∀ i : ℕ, 0 ≤ τ i) (hmax : ∀ i : ℕ, τ i ≤ τ_max) :
    Summable (fun i : ℕ ↦ γ ^ i * τ i) := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (pow_nonneg hγ₀ i) (hmin i))
    (fun i ↦ mul_le_mul_of_nonneg_left (hmax i) (pow_nonneg hγ₀ i)) ?_
  exact (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right τ_max

/-- For $\gamma \in [0, 1)$ and bounded non-negative inter-event times
$0 \le \tau_i \le \bar{\tau}_{\max}$, the partial sums `partialDIET γ τ` converge to
$\sum_{i=0}^\infty \gamma^i \tau_i$ and `discountedInterEventTime γ τ` equals the infinite series
$\sum_{i=0}^\infty \gamma^i \tau_i$. -/
theorem discountedInterEventTime_eq_tsum {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {τ : ℕ → ℝ} {τ_max : ℝ} (hmin : ∀ i : ℕ, 0 ≤ τ i) (hmax : ∀ i : ℕ, τ i ≤ τ_max) :
    discountedInterEventTime γ τ = ∑' i : ℕ, γ ^ i * τ i := by
  have hsum := (summable_discounted_interEventTime hγ₀ hγ₁ hmin hmax).hasSum
  have htend : Tendsto (partialDIET γ τ) atTop (nhds (∑' i : ℕ, γ ^ i * τ i)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact htend.liminf_eq

/-- If $\gamma \in [0, 1)$ and $\underline{\tau} \le \tau_i \le \bar{\tau}_{\max}$ with
$0 \le \underline{\tau}$ for all $i \in \mathbb{N}$, then the discounted inter-event time lies in
$[\frac{\underline{\tau}}{1 - \gamma}, \frac{\bar{\tau}_{\max}}{1 - \gamma}]$. -/
theorem discountedInterEventTime_bounds {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {τ : ℕ → ℝ} {τ_min τ_max : ℝ} (hτ_min₀ : 0 ≤ τ_min)
    (hmin : ∀ i : ℕ, τ_min ≤ τ i) (hmax : ∀ i : ℕ, τ i ≤ τ_max) :
    τ_min / (1 - γ) ≤ discountedInterEventTime γ τ ∧
      discountedInterEventTime γ τ ≤ τ_max / (1 - γ) := by
  have h0 : ∀ i : ℕ, 0 ≤ τ i := fun i ↦ le_trans hτ_min₀ (hmin i)
  rw [discountedInterEventTime_eq_tsum hγ₀ hγ₁ h0 hmax]
  have hgeom := hasSum_geometric_of_lt_one hγ₀ hγ₁
  have hsum_tau := (summable_discounted_interEventTime hγ₀ hγ₁ h0 hmax).hasSum
  have hsum_low : HasSum (fun i : ℕ ↦ γ ^ i * τ_min) (τ_min / (1 - γ)) := by
    simpa [div_eq_inv_mul, mul_comm] using hgeom.mul_right τ_min
  have hsum_high : HasSum (fun i : ℕ ↦ γ ^ i * τ_max) (τ_max / (1 - γ)) := by
    simpa [div_eq_inv_mul, mul_comm] using hgeom.mul_right τ_max
  exact ⟨hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (hmin i) (pow_nonneg hγ₀ i))
      hsum_low hsum_tau,
    hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (hmax i) (pow_nonneg hγ₀ i))
      hsum_tau hsum_high⟩

end InterEventMetrics

section OptimizationLayerAbstraction

variable {E : Type*}

/-- Single-step inter-event time reward $r(x, \delta) := \min\{\tau_\Xi(x), \delta\}$ exposed to
the upper optimization layer when deadline $\delta$ is prescribed at state $x$. -/
noncomputable def deadlineReward (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) (x : E) (δ : ℝ) :
    ℝ :=
  min (interEventTime Ξ φ δ_max x) δ

@[simp]
theorem deadlineReward_def (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) (x : E) (δ : ℝ) :
    deadlineReward Ξ φ δ_max x δ = min (interEventTime Ξ φ δ_max x) δ := by rfl

/-- When $0 \le \delta \le \delta_{\max}$, the reward $r(x, \delta) = \min\{\tau_\Xi(x), \delta\}$
equals the deadline-capped inter-event time `interEventTimeWithDeadline Ξ φ δ x`. -/
theorem deadlineReward_eq_interEventTimeWithDeadline (Ξ : E → E → ℝ) (φ : ℝ → E → E)
    {δ δ_max : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ δ_max) (x : E) :
    deadlineReward Ξ φ δ_max x δ = interEventTimeWithDeadline Ξ φ δ x :=
  (interEventTimeWithDeadline_eq_min_interEventTime Ξ φ hδ hle x).symm

/-- Discrete-time transition map $G(x, \delta) = J(\phi(r(x, \delta), x))$ abstracting one
event-triggered flow-and-jump cycle of the lower safety layer under deadline input $\delta$. -/
noncomputable def abstractedStep (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (x : E) (δ : ℝ) : E :=
  J (φ (deadlineReward Ξ φ δ_max x δ) x)

/-- State trajectory $x_{i+1} = G(x_i, \mathcal{D}(x_i))$ of the higher-layer discrete-time
control system under deadline policy $\mathcal{D} : E \to \mathbb{R}$. -/
noncomputable def abstractedTrajectory (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (D : E → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | i + 1 =>
    let x_i := abstractedTrajectory Ξ φ J δ_max D x₀ i
    abstractedStep Ξ φ J δ_max x_i (D x_i)

@[simp]
theorem abstractedTrajectory_zero (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (D : E → ℝ) (x₀ : E) :
    abstractedTrajectory Ξ φ J δ_max D x₀ 0 = x₀ := by rfl

theorem abstractedTrajectory_succ (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (D : E → ℝ) (x₀ : E) (i : ℕ) :
    abstractedTrajectory Ξ φ J δ_max D x₀ (i + 1) =
      abstractedStep Ξ φ J δ_max (abstractedTrajectory Ξ φ J δ_max D x₀ i)
        (D (abstractedTrajectory Ξ φ J δ_max D x₀ i)) := by rfl

/-- For any deadline policy $\mathcal{D} : E \to [0, \delta_{\max}]$, the discrete-time abstracted
trajectory $x_{i+1} = G(x_i, \mathcal{D}(x_i))$ coincides at every step $i \in \mathbb{N}$ with
the sampled event states $x(t_i)$ of the continuous-time dynamic-deadline ETC system. -/
theorem abstractedTrajectory_eq_deadlineEventState (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E)
    {δ_max : ℝ} {D : E → ℝ} (hD : ∀ x : E, 0 ≤ D x ∧ D x ≤ δ_max) (t₀ : ℝ) (x₀ : E) (i : ℕ) :
    abstractedTrajectory Ξ φ J δ_max D x₀ i = deadlineEventState Ξ φ J D t₀ x₀ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [abstractedTrajectory_succ, deadlineEventState_succ, ih]
    set x_i := deadlineEventState Ξ φ J D t₀ x₀ i
    rw [abstractedStep,
      deadlineReward_eq_interEventTimeWithDeadline Ξ φ (hD x_i).1 (hD x_i).2 x_i]

/-- For any deadline policy $\mathcal{D} : E \to [0, \delta_{\max}]$, the $s$-th triggering instant
$t_s$ equals $t_0 + \sum_{i=0}^{s-1} r(x_i, \mathcal{D}(x_i))$. -/
theorem deadlineEventTime_eq_sum_deadlineReward (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E)
    {δ_max : ℝ} {D : E → ℝ} (hD : ∀ x : E, 0 ≤ D x ∧ D x ≤ δ_max) (t₀ : ℝ) (x₀ : E) (s : ℕ) :
    deadlineEventTime Ξ φ J D t₀ x₀ s =
      t₀ + ∑ i ∈ range s,
        deadlineReward Ξ φ δ_max (abstractedTrajectory Ξ φ J δ_max D x₀ i)
          (D (abstractedTrajectory Ξ φ J δ_max D x₀ i)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, deadlineEventTime_succ,
      abstractedTrajectory_eq_deadlineEventState Ξ φ J hD t₀ x₀ s]
    set x_s := deadlineEventState Ξ φ J D t₀ x₀ s
    rw [deadlineReward_eq_interEventTimeWithDeadline Ξ φ (hD x_s).1 (hD x_s).2 x_s]

/-- Sequence of single-step inter-event rewards $\tau_i = r(x_i, \mathcal{D}(x_i))$ generated by a
deadline policy $\mathcal{D}$ from initial condition $x_0$. -/
noncomputable def policyRewardSeq (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (D : E → ℝ) (x₀ : E) (i : ℕ) : ℝ :=
  let x_i := abstractedTrajectory Ξ φ J δ_max D x₀ i
  deadlineReward Ξ φ δ_max x_i (D x_i)

/-- Discounted inter-event time (DIET) $\bar{\tau}_\gamma(x_0) = \liminf_{s \to \infty}
\sum_{i=0}^s \gamma^i r(x_i, \mathcal{D}(x_i))$ achieved by deadline policy $\mathcal{D}$ from
initial state $x_0$. -/
noncomputable def policyDIET (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (D : E → ℝ) (γ : ℝ) (x₀ : E) : ℝ :=
  discountedInterEventTime γ (policyRewardSeq Ξ φ J δ_max D x₀)

/-- Predicate specifying that a deadline policy $\mathcal{D}^* : E \to [\delta_{\min},
\delta_{\max}]$ solves the optimization-layer optimal control problem (Problem 2) by maximizing
$\bar{\tau}_\gamma(x_0)$ across all admissible deadline policies for every initial condition
$x_0 \in E$. -/
def IsOptimalDeadlinePolicy (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_min δ_max γ : ℝ)
    (D_star : E → ℝ) : Prop :=
  (∀ x : E, δ_min ≤ D_star x ∧ D_star x ≤ δ_max) ∧
    ∀ D : E → ℝ, (∀ x : E, δ_min ≤ D x ∧ D x ≤ δ_max) →
      ∀ x₀ : E, policyDIET Ξ φ J δ_max D γ x₀ ≤ policyDIET Ξ φ J δ_max D_star γ x₀

/-- Greedy nominal triggering conditions offer larger single-step rewards (Remark 1): if $\Xi_1$
dominates $\Xi_2$ (so $\Xi_1$ is less conservative and has larger nominal inter-event times
$\tau_{\Xi_1}(x) \ge \tau_{\Xi_2}(x)$), then for every state $x$ and deadline $\delta$,
$r_{\Xi_2}(x, \delta) \le r_{\Xi_1}(x, \delta)$. -/
theorem greedy_trigger_reward_le {Ξ₁ Ξ₂ : E → E → ℝ} (hdom : DominatesTrigger Ξ₁ Ξ₂)
    (φ : ℝ → E → E) {δ_max : ℝ} (hδ : 0 ≤ δ_max) (x : E) (δ : ℝ) :
    deadlineReward Ξ₂ φ δ_max x δ ≤ deadlineReward Ξ₁ φ δ_max x δ :=
  min_le_min_right δ (hdom.interEventTime_le φ hδ x)

/-- Greedy nominal triggering conditions enlarge the space of achievable DIET values (Remark 1):
if $\Xi_1$ dominates $\Xi_2$, then for every deadline policy $\mathcal{D}$ applied to $\Xi_2$, the
effective deadline policy $\tilde{\mathcal{D}}(x) := \min\{\tau_{\Xi_2}(x), \mathcal{D}(x)\}$
applied to the greedier trigger $\Xi_1$ produces the exact same reward sequence, state trajectory,
and DIET $\bar{\tau}_\gamma(x_0)$ for every initial state $x_0$. -/
theorem greedy_trigger_improves_diet {Ξ₁ Ξ₂ : E → E → ℝ} (hdom : DominatesTrigger Ξ₁ Ξ₂)
    (φ : ℝ → E → E) (J : E → E) {δ_max : ℝ} (hδ : 0 ≤ δ_max) (D : E → ℝ) (γ : ℝ) (x₀ : E) :
    let D_tilde := fun x ↦ min (interEventTime Ξ₂ φ δ_max x) (D x)
    (∀ x : E, deadlineReward Ξ₁ φ δ_max x (D_tilde x) = deadlineReward Ξ₂ φ δ_max x (D x)) ∧
      (∀ i : ℕ, abstractedTrajectory Ξ₁ φ J δ_max D_tilde x₀ i =
        abstractedTrajectory Ξ₂ φ J δ_max D x₀ i) ∧
      policyDIET Ξ₁ φ J δ_max D_tilde γ x₀ = policyDIET Ξ₂ φ J δ_max D γ x₀ := by
  intro D_tilde
  have hrew : ∀ x : E,
      deadlineReward Ξ₁ φ δ_max x (D_tilde x) = deadlineReward Ξ₂ φ δ_max x (D x) := by
    intro x
    simp only [deadlineReward, D_tilde, ← min_assoc,
      min_eq_right (hdom.interEventTime_le φ hδ x)]
  have htraj : ∀ i : ℕ,
      abstractedTrajectory Ξ₁ φ J δ_max D_tilde x₀ i =
        abstractedTrajectory Ξ₂ φ J δ_max D x₀ i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [abstractedTrajectory_succ, abstractedStep, ih, hrew]
  refine ⟨hrew, htraj, ?_⟩
  unfold policyDIET
  congr 1
  ext i
  simp only [policyRewardSeq, htraj i, hrew]

/-- Safe online learning across episodes (Remark 2): for any sequence of deadline policies
$\{\mathcal{D}_j\}_{j \in \mathbb{N}}$ updated online during learning, as long as each policy takes
values in $[\delta_{\min}, \delta_{\max}]$ with $\delta_{\min} > 0$, every episode $j$ preserves
$\Xi < 0$ on all inter-event intervals and satisfies the safety/control objective `Obj`. -/
theorem online_learning_episode_safe (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E)
    {Obj : (ℕ → ℝ × E) → Prop} (hObj : IsObjectiveBasedTrigger Ξ φ Obj)
    {δ_min δ_max : ℝ} (hδ_min : 0 < δ_min) (D_seq : ℕ → E → ℝ)
    (hD : ∀ (j : ℕ) (x : E), δ_min ≤ D_seq j x ∧ D_seq j x ≤ δ_max)
    (j : ℕ) (t₀ : ℝ) (x₀ : E) :
    Obj (deadlineEventSeq Ξ φ J (D_seq j) t₀ x₀) :=
  (trigger_with_deadlines_enforces_objectives Ξ φ J hObj hδ_min (hD j) t₀ x₀).2

end OptimizationLayerAbstraction

section ReinforcementLearningAndAlgorithm1

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Discretized Bellman policy evaluation operator:
$(T^{\tilde{\mathcal{D}}} V)(\mathbf{x}) =
\mathbb{E}[R(\mathbf{x}, \tilde{\mathcal{D}}(\mathbf{x}))] +
\gamma \sum_{\mathbf{x}' \in \mathcal{S}}
P_{\mathbf{x}\mathbf{x}'}(\tilde{\mathcal{D}}(\mathbf{x})) V(\mathbf{x}')$. -/
def bellmanPolicyEval [Fintype S] (R : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ) (D : S → A)
    (V : S → ℝ) (x : S) : ℝ :=
  R x (D x) + γ * ∑ x' : S, P x (D x) x' * V x'

/-- State value function $V(\mathbf{x}) = \max_{a \in \mathcal{A}} Q(\mathbf{x}, a)$ induced by an
action-value function $Q : \mathcal{S} \to \mathcal{A} \to \mathbb{R}$. -/
def valueFromQ (Q : S → A → ℝ) (x : S) : ℝ :=
  univ.sup' univ_nonempty (fun a ↦ Q x a)

theorem le_valueFromQ (Q : S → A → ℝ) (x : S) (a : A) :
    Q x a ≤ valueFromQ Q x :=
  le_sup' (fun d ↦ Q x d) (mem_univ a)

theorem valueFromQ_le_iff (Q : S → A → ℝ) (x : S) (c : ℝ) :
    valueFromQ Q x ≤ c ↔ ∀ a : A, Q x a ≤ c := by
  simp [valueFromQ]

/-- Bellman action-value operator
$Q(\mathbf{x}, \delta) = \mathbb{E}[R(\mathbf{x}, \delta)] +
\gamma \sum_{\mathbf{x}' \in \mathcal{S}} P_{\mathbf{x}\mathbf{x}'}(\delta) V(\mathbf{x}')$. -/
def bellmanOptimalQ [Fintype S] (R : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ) (V : S → ℝ) (x : S)
    (a : A) : ℝ :=
  R x a + γ * ∑ x' : S, P x a x' * V x'

/-- Bellman optimality operator on state value functions:
$(T^* V)(\mathbf{x}) = \max_{\delta \in \mathcal{A}} \left\{ \mathbb{E}[R(\mathbf{x}, \delta)] +
\gamma \sum_{\mathbf{x}' \in \mathcal{S}}
P_{\mathbf{x}\mathbf{x}'}(\delta) V(\mathbf{x}') \right\}$. -/
def bellmanOptimalV [Fintype S] (R : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ) (V : S → ℝ)
    (x : S) : ℝ :=
  valueFromQ (bellmanOptimalQ R P γ V) x

/-- A discretized deadline policy $\tilde{\mathcal{D}}^* : \mathcal{S} \to \mathcal{A}$ is greedy
with respect to $Q : \mathcal{S} \to \mathcal{A} \to \mathbb{R}$ if
$\tilde{\mathcal{D}}^*(\mathbf{x}) \in \mathrm{argmax}_{\delta \in \mathcal{A}}
Q(\mathbf{x}, \delta)$ for every state $\mathbf{x} \in \mathcal{S}$. -/
def IsGreedyDeadlinePolicy (Q : S → A → ℝ) (D : S → A) : Prop :=
  ∀ x : S, Q x (D x) = valueFromQ Q x

@[simp]
theorem isGreedyDeadlinePolicy_iff (Q : S → A → ℝ) (D : S → A) :
    IsGreedyDeadlinePolicy Q D ↔ ∀ x : S, Q x (D x) = valueFromQ Q x := Iff.rfl

/-- On any finite nonempty action space $\mathcal{A}$, every action-value function
$Q : \mathcal{S} \to \mathcal{A} \to \mathbb{R}$ admits a greedy deadline policy
$\tilde{\mathcal{D}}^*(\mathbf{x}) \in \mathrm{argmax}_{\delta \in \mathcal{A}}
Q(\mathbf{x}, \delta)$. -/
theorem exists_isGreedyDeadlinePolicy (Q : S → A → ℝ) :
    ∃ D : S → A, IsGreedyDeadlinePolicy Q D ∧ ∀ (x : S) (a : A), Q x a ≤ Q x (D x) := by
  classical
  have hex : ∀ x : S, ∃ a : A, Q x a = valueFromQ Q x := by
    intro x
    obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (fun d ↦ Q x d)
    exact ⟨a, ha.symm⟩
  choose D hD using hex
  refine ⟨D, hD, fun x a ↦ ?_⟩
  rw [hD x]
  exact le_valueFromQ Q x a

/-- Bellman optimality consistency: if $Q^*(\mathbf{x}, \delta) = \mathbb{E}[R(\mathbf{x}, \delta)]
+ \gamma \sum_{\mathbf{x}' \in \mathcal{S}} P_{\mathbf{x}\mathbf{x}'}(\delta) V^*(\mathbf{x}')$ and
$V^*(\mathbf{x}) = \max_{\delta \in \mathcal{A}} Q^*(\mathbf{x}, \delta)$, then $V^*$ satisfies the
Bellman optimality equation $T^* V^* = V^*$, and every greedy policy
$\tilde{\mathcal{D}}^*(\mathbf{x}) \in \mathrm{argmax}_{\delta \in \mathcal{A}}
Q^*(\mathbf{x}, \delta)$ satisfies $T^{\tilde{\mathcal{D}}^*} V^* = V^*$. -/
theorem greedy_policy_bellman_optimal [Fintype S] (R : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (Q_star : S → A → ℝ) (V_star : S → ℝ)
    (hQ : Q_star = bellmanOptimalQ R P γ V_star)
    (hV : V_star = valueFromQ Q_star)
    {D_star : S → A} (hD : IsGreedyDeadlinePolicy Q_star D_star) :
    bellmanOptimalV R P γ V_star = V_star ∧
      bellmanPolicyEval R P γ D_star V_star = V_star := by
  constructor
  · ext x
    rw [bellmanOptimalV, ← hQ, hV]
  · ext x
    have h1 : bellmanPolicyEval R P γ D_star V_star x =
        bellmanOptimalQ R P γ V_star x (D_star x) := rfl
    rw [h1, ← hQ, hD x, hV]

/-- Standard single-transition Q-learning update:
$Q_{i+1}(\mathbf{x}, \delta) = (1 - \alpha_i) Q_i(\mathbf{x}, \delta) +
\alpha_i (R(\mathbf{x}, \delta) + \gamma V_i(\mathbf{x}'))$ at the visited state-action pair
$(\mathbf{x}, \delta)$, leaving all other entries unchanged. -/
def qLearningSingleUpdate [DecidableEq S] [DecidableEq A] (Q : S → A → ℝ) (α γ : ℝ)
    (x : S) (a : A) (r : ℝ) (x' : S) : S → A → ℝ :=
  fun s d ↦
    if s = x ∧ d = a then
      (1 - α) * Q x a + α * (r + γ * valueFromQ Q x')
    else
      Q s d

@[simp]
theorem qLearningSingleUpdate_self [DecidableEq S] [DecidableEq A] (Q : S → A → ℝ) (α γ : ℝ)
    (x : S) (a : A) (r : ℝ) (x' : S) :
    qLearningSingleUpdate Q α γ x a r x' x a =
      (1 - α) * Q x a + α * (r + γ * valueFromQ Q x') := by
  simp [qLearningSingleUpdate]

/-- Multi-action Q-learning update for deadline learning (Algorithm 1): given one observed
triggering interval $[t_i, t_{i+1}]$ under deadline $\delta$ from state $\mathbf{x}_i =
\mathbf{x}(t_i)$, updates $Q_i(\mathbf{x}_i, a')$ for all actions $a' \in \mathcal{A}$ with
$\text{actVal}(a') \le t_{i+1} - t_i$ using reward $R = \text{actVal}(a')$ and counterfactual state
$\mathbf{x}(t_i + \text{actVal}(a'))$, and when $t_{i+1} - t_i < \delta$ (trigger dictated by
$\Xi$), also updates all actions $a' \in \mathcal{A}$ with $\text{actVal}(a') > t_{i+1} - t_i$
using reward $R = t_{i+1} - t_i$ and state $\mathbf{x}(t_{i+1})$. -/
noncomputable def algUpdateQ [DecidableEq S] (Q_i : S → A → ℝ) (α γ : ℝ) (t_i t_next δ : ℝ)
    (actVal : A → ℝ) (x_traj : ℝ → S) : S → A → ℝ :=
  let x_i := x_traj t_i
  let Δt := t_next - t_i
  fun s a' ↦
    if s = x_i then
      if actVal a' ≤ Δt then
        let R := actVal a'
        let V := valueFromQ Q_i (x_traj (t_i + actVal a'))
        (1 - α) * Q_i x_i a' + α * (R + γ * V)
      else if Δt < δ then
        let R := Δt
        let V := valueFromQ Q_i (x_traj t_next)
        (1 - α) * Q_i x_i a' + α * (R + γ * V)
      else
        Q_i s a'
    else
      Q_i s a'

/-- At any state $\mathbf{s} \neq \mathbf{x}(t_i)$, Algorithm 1 leaves $Q_i(\mathbf{s}, a')$
unchanged. -/
theorem algUpdateQ_of_ne [DecidableEq S] (Q_i : S → A → ℝ) (α γ : ℝ) (t_i t_next δ : ℝ)
    (actVal : A → ℝ) (x_traj : ℝ → S) {s : S} (hs : s ≠ x_traj t_i) (a' : A) :
    algUpdateQ Q_i α γ t_i t_next δ actVal x_traj s a' = Q_i s a' := by
  simp [algUpdateQ, hs]

/-- Counterfactual reward and trigger-time exactness of Algorithm 1: when a trigger occurs at
$t_{i+1} = t_i + r(x_i, \delta) = t_i + \min\{\tau_\Xi(x_i), \delta\}$,
(1) for every action $a'$ in the first loop ($\text{actVal}(a') \le t_{i+1} - t_i$), the true
counterfactual reward $r(x_i, \text{actVal}(a'))$ equals $\text{actVal}(a')$ and the counterfactual
trigger time equals $t_i + \text{actVal}(a')$;
(2) when $t_{i+1} - t_i < \delta$ (the event is dictated by $\Xi$), for every action $a'$ in the
second loop ($\text{actVal}(a') > t_{i+1} - t_i$), the true counterfactual reward
$r(x_i, \text{actVal}(a'))$ equals $t_{i+1} - t_i$ and the counterfactual trigger time equals
$t_{i+1}$. -/
theorem algUpdateQ_counterfactual_reward_exact {E : Type*} [DecidableEq S]
    (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) (Q_i : S → A → ℝ) (α γ : ℝ)
    (t_i t_next δ : ℝ) (actVal : A → ℝ) (x_traj : ℝ → S) (x_i : E)
    (hΔt : t_next - t_i = deadlineReward Ξ φ δ_max x_i δ) :
    (∀ a' : A, actVal a' ≤ t_next - t_i →
      deadlineReward Ξ φ δ_max x_i (actVal a') = actVal a' ∧
      algUpdateQ Q_i α γ t_i t_next δ actVal x_traj (x_traj t_i) a' =
        (1 - α) * Q_i (x_traj t_i) a' +
          α * (deadlineReward Ξ φ δ_max x_i (actVal a') +
            γ * valueFromQ Q_i (x_traj (t_i + deadlineReward Ξ φ δ_max x_i (actVal a'))))) ∧
    (t_next - t_i < δ → ∀ a' : A, t_next - t_i < actVal a' →
      deadlineReward Ξ φ δ_max x_i (actVal a') = t_next - t_i ∧
      t_i + deadlineReward Ξ φ δ_max x_i (actVal a') = t_next ∧
      algUpdateQ Q_i α γ t_i t_next δ actVal x_traj (x_traj t_i) a' =
        (1 - α) * Q_i (x_traj t_i) a' +
          α * (deadlineReward Ξ φ δ_max x_i (actVal a') +
            γ * valueFromQ Q_i (x_traj (t_i + deadlineReward Ξ φ δ_max x_i (actVal a'))))) := by
  have htau_ge : t_next - t_i ≤ interEventTime Ξ φ δ_max x_i := by
    rw [hΔt, deadlineReward]
    exact min_le_left _ _
  constructor
  · intro a' ha'
    have hrew : deadlineReward Ξ φ δ_max x_i (actVal a') = actVal a' :=
      min_eq_right (le_trans ha' htau_ge)
    refine ⟨hrew, ?_⟩
    simp only [algUpdateQ, ↓reduceIte, ha', hrew]
  · intro hlt a' ha'
    have htau_eq : interEventTime Ξ φ δ_max x_i = t_next - t_i := by
      have hmin : min (interEventTime Ξ φ δ_max x_i) δ < δ := by
        rwa [← deadlineReward_def, ← hΔt]
      have hle : interEventTime Ξ φ δ_max x_i ≤ δ := le_of_lt (min_lt_iff.mp hmin |>.resolve_right
        (lt_irrefl δ))
      rw [hΔt, deadlineReward, min_eq_left hle]
    have hrew : deadlineReward Ξ φ δ_max x_i (actVal a') = t_next - t_i := by
      rw [deadlineReward, htau_eq, min_eq_left (le_of_lt ha')]
    have htime : t_i + deadlineReward Ξ φ δ_max x_i (actVal a') = t_next := by
      rw [hrew, add_sub_cancel]
    have hnot_le : ¬ actVal a' ≤ t_next - t_i := not_le_of_gt ha'
    refine ⟨hrew, htime, ?_⟩
    simp only [algUpdateQ, ↓reduceIte, hnot_le, hlt, hrew, add_sub_cancel]

/-- At the actually executed deadline action $a \in \mathcal{A}$ (with $\text{actVal}(a) = \delta$
and $t_{i+1} - t_i = \min\{\tau_\Xi(x_i), \delta\} \le \delta$), Algorithm 1 agrees with the
standard single-action Q-learning update at $(\mathbf{x}(t_i), a)$. -/
theorem algUpdateQ_eq_singleUpdate_at_taken [DecidableEq S] [DecidableEq A]
    (Q_i : S → A → ℝ) (α γ : ℝ) (t_i t_next : ℝ) (actVal : A → ℝ) (x_traj : ℝ → S) (a : A)
    (hΔt_le : t_next - t_i ≤ actVal a) :
    algUpdateQ Q_i α γ t_i t_next (actVal a) actVal x_traj (x_traj t_i) a =
      qLearningSingleUpdate Q_i α γ (x_traj t_i) a (t_next - t_i) (x_traj t_next)
        (x_traj t_i) a := by
  rw [qLearningSingleUpdate_self]
  rcases lt_or_eq_of_le hΔt_le with hlt | heq
  · have hnot_le : ¬ actVal a ≤ t_next - t_i := not_le_of_gt hlt
    simp [algUpdateQ, hnot_le, hlt]
  · have htime : t_i + actVal a = t_next := by linarith
    simp [algUpdateQ, heq, htime]

end ReinforcementLearningAndAlgorithm1

end Papers.arxiv_2409_09812
