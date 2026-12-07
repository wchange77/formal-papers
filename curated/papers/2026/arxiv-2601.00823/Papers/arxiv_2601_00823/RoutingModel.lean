module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin R. Ellis-Mohr, Max Hartman, Lav R.
   Varshney, "Energy-Aware Routing to Large Reasoning Models", arXiv:2601.00823 (v2),
   https://arxiv.org/abs/2601.00823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.WithBot
public import Papers.arxiv_2601_00823.BatteryDynamics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Energy-Aware LRM Routing Model and Myopic Consumption Pessimism

Formalization of Sections 2.1–2.4, Section 2.6, Section 3.1–3.3, and Appendix A
(`lem:lump_pessimistic`) of Austin R. Ellis-Mohr, Max Hartman, and Lav R. Varshney,
*Energy-Aware Routing to Large Reasoning Models* (`arXiv:2601.00823v2`).

## Main declarations

- `Task`, `IsWellFormedTask`, `taskEnergy`, `MeetsTolerance`, `minServiceTime`: task
  specifications, service energy $E_i(x, \tau)$, tolerance threshold, and $\tau_i^*(x)$.
- `remainingSlack`, `feasibleModels`, `notMem_feasibleModels_of_slack_lt`,
  `feasibleModels_ssubset_of_dropout`, `effectiveFeasibleModels`,
  `feasibleModels_sub_of_overhead`: slack $\sigma(x, t)$, feasible model set $\mathcal{M}_F(x, t)$,
  model dropout contraction, and contraction under dispatcher latency overhead $\xi$.
- `TaskDispatch`, `IsFeasibleDispatch`, `IsInQueue`, `IsInService`, `isInQueue_not_isInService`,
  `task_lifecycle_trichotomy`, `aggregateBatchConsumption`: dispatch feasibility, queue/service
  lifecycle partition, and per-slot batch consumption.
- `modelMinEnergy`, `arrivalFeasibleFinset`, `arrivalFeasibleMinEnergy`, `perTaskExcessEnergy`,
  `perTaskExcessEnergy_eq_zero_of_optimal`, `effectiveArrivalFeasibleFinset`,
  `effectiveArrivalFeasibleMinEnergy`,
  `arrivalFeasibleMinEnergy_le_effectiveArrivalFeasibleMinEnergy`,
  `arrivalFeasibleMinEnergy_lt_effectiveArrivalFeasibleMinEnergy`: benchmark $E_{\mathrm{LB}}(x)$,
  nonnegative excess energy with equality at the lower bound, and overhead energy inflation.
- `lumpedMyopicConsumption`, `distributedMyopicConsumption`,
  `sum_distributedMyopicConsumption_le_lumped`, `lumpedMyopic_battery_le_distributed`,
  `distributedMyopic_deficit_le_lumped`, `streamServiceConsumption`,
  `distributedMyopicConsumption_eq_streamServiceConsumption`,
  `sum_arrivalFeasibleMinEnergy_le_sum_streamServiceConsumption`,
  `avg_arrivalFeasibleMinEnergy_le_avg_streamServiceConsumption`,
  `exists_routing_myopic_witness`: myopic pessimism (`lem:lump_pessimistic`), distributed myopic
  service equivalence, policy-independent consumption lower bounds, and a 2-slot witness.
-/

@[expose] public section

namespace Papers.arxiv_2601_00823

/-! ### Tasks, requirements, and service energy -/

/-- Routing task $x = (\theta, (\lambda, \varepsilon))$ arriving at discrete slot $t_0(x)$. -/
@[ext]
structure Task (Θ : Type*) where
  /-- Task descriptor $\theta \in \Theta$ (e.g. difficulty and context conditions). -/
  descriptor : Θ
  /-- Latency deadline $\lambda(x)$ measured relative to arrival. -/
  latency : ℝ
  /-- Error tolerance $\varepsilon(x) \in (0, 1)$. -/
  tolerance : ℝ
  /-- Discrete arrival time slot $t_0(x)$. -/
  arrivalTime : ℕ

/-- Well-formedness conditions $\lambda(x) > 0$ and $0 < \varepsilon(x) < 1$ for a task. -/
def IsWellFormedTask {Θ : Type*} (x : Task Θ) : Prop :=
  0 < x.latency ∧ 0 < x.tolerance ∧ x.tolerance < 1
/-- Definitional unfolding of `IsWellFormedTask`. -/
lemma isWellFormedTask_def {Θ : Type*} (x : Task Θ) :
    IsWellFormedTask x ↔ 0 < x.latency ∧ 0 < x.tolerance ∧ x.tolerance < 1 := Iff.rfl

/-- Total service energy $E_i(x, \tau) = \sum_{u=1}^{\tau} e_i(x, u)$ over thinking time `τ`. -/
def taskEnergy {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (i : M) (x : Task Θ) (τ : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 τ, e i x u
/-- Definitional unfolding of `taskEnergy`. -/
lemma taskEnergy_def {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (i : M) (x : Task Θ) (τ : ℕ) :
    taskEnergy e i x τ = ∑ u ∈ Finset.Icc 1 τ, e i x u := rfl

@[simp, grind =]
lemma taskEnergy_zero {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (i : M) (x : Task Θ) :
    taskEnergy e i x 0 = 0 := by simp [taskEnergy]

@[simp, grind =]
lemma taskEnergy_succ {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (i : M) (x : Task Θ) (τ : ℕ) :
    taskEnergy e i x (τ + 1) = taskEnergy e i x τ + e i x (τ + 1) := by
  have hset : Finset.Icc 1 (τ + 1) = insert (τ + 1) (Finset.Icc 1 τ) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [taskEnergy_def, hset, Finset.sum_insert (by simp), taskEnergy_def, add_comm]

/-- Nonnegativity of `taskEnergy` under nonnegative per-slot energy rates for $u \ge 1$. -/
theorem taskEnergy_nonneg {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (i : M) (x : Task Θ)
    (he : ∀ u, 1 ≤ u → 0 ≤ e i x u) (τ : ℕ) : 0 ≤ taskEnergy e i x τ :=
  Finset.sum_nonneg fun u hu ↦ he u (Finset.mem_Icc.mp hu).1

/-- Monotonicity of `taskEnergy` in thinking time `τ` when slot rates are nonnegative. -/
theorem taskEnergy_mono {M Θ : Type*} {e : M → Task Θ → ℕ → ℝ} {i : M} {x : Task Θ}
    (he : ∀ u, 1 ≤ u → 0 ≤ e i x u) {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) :
    taskEnergy e i x τ₁ ≤ taskEnergy e i x τ₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hτ)
    fun u hu _ ↦ he u (Finset.mem_Icc.mp hu).1

/-! ### Tolerance constraint, minimum service time, and feasible sets -/

/-- Reliability tolerance constraint $\psi_i(\theta; \tau) \ge 1 - \varepsilon$. -/
def MeetsTolerance {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (i : M) (x : Task Θ) (τ : ℕ) : Prop :=
  1 - x.tolerance ≤ ψ i x.descriptor τ
/-- Definitional unfolding of `MeetsTolerance`. -/
lemma meetsTolerance_def {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (i : M) (x : Task Θ) (τ : ℕ) :
    MeetsTolerance ψ i x τ ↔ 1 - x.tolerance ≤ ψ i x.descriptor τ := Iff.rfl

/-- Minimum service time
$\tau_i^*(x) = \min\{\tau \ge 0 : \psi_i(\theta; \tau) \ge 1 - \varepsilon\}$
in `WithTop ℕ`, taking value `⊤` when no thinking time meets tolerance. -/
noncomputable def minServiceTime {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (i : M) (x : Task Θ) :
    WithTop ℕ := by
  classical exact if h : ∃ τ : ℕ, MeetsTolerance ψ i x τ then (Nat.find h : WithTop ℕ) else ⊤

/-- Characterization of `minServiceTime ψ i x = ↑τ` as minimality of `τ`. -/
theorem minServiceTime_eq_coe_iff {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (i : M) (x : Task Θ)
    (τ : ℕ) :
    minServiceTime ψ i x = (τ : WithTop ℕ) ↔
      MeetsTolerance ψ i x τ ∧ ∀ τ' < τ, ¬MeetsTolerance ψ i x τ' := by
  classical
  rw [minServiceTime]; split_ifs with hex
  · exact WithTop.coe_eq_coe.trans (Nat.find_eq_iff hex)
  · exact ⟨fun h ↦ absurd h WithTop.top_ne_coe, fun ⟨hτ, _⟩ ↦ absurd ⟨τ, hτ⟩ hex⟩

/-- If `minServiceTime ψ i x = ↑τ`, then thinking time `τ` meets the tolerance constraint. -/
theorem meetsTolerance_of_minServiceTime_eq_coe {M Θ : Type*} {ψ : M → Θ → ℕ → ℝ} {i : M}
    {x : Task Θ} {τ : ℕ} (h : minServiceTime ψ i x = (τ : WithTop ℕ)) :
    MeetsTolerance ψ i x τ := ((minServiceTime_eq_coe_iff ψ i x τ).mp h).1

/-- Any `τ` meeting the tolerance constraint bounds `minServiceTime` from above. -/
theorem le_minServiceTime_of_meetsTolerance {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (i : M)
    (x : Task Θ) {τ : ℕ} (hτ : MeetsTolerance ψ i x τ) :
    minServiceTime ψ i x ≤ (τ : WithTop ℕ) := by
  classical
  have hex : ∃ τ' : ℕ, MeetsTolerance ψ i x τ' := ⟨τ, hτ⟩
  rw [minServiceTime, dite_eq_left hex]; exact WithTop.coe_le_coe.mpr (Nat.find_min' hex hτ)

/-- Finiteness characterization of `minServiceTime`. -/
theorem minServiceTime_ne_top_iff {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (i : M) (x : Task Θ) :
    minServiceTime ψ i x ≠ ⊤ ↔ ∃ τ : ℕ, MeetsTolerance ψ i x τ := by
  classical
  rw [minServiceTime]; split_ifs with hex
  · exact iff_of_true WithTop.coe_ne_top hex
  · exact iff_of_false (not_not.mpr rfl) hex

/-- Remaining time-to-deadline slack $\sigma(x, t) = t_0(x) + \lambda(x) - t$ at time `t`. -/
def remainingSlack {Θ : Type*} (x : Task Θ) (t : ℕ) : ℝ :=
  (x.arrivalTime : ℝ) + x.latency - (t : ℝ)
/-- Definitional unfolding of `remainingSlack`. -/
lemma remainingSlack_def {Θ : Type*} (x : Task Θ) (t : ℕ) :
    remainingSlack x t = (x.arrivalTime : ℝ) + x.latency - (t : ℝ) := rfl

@[simp, grind =]
lemma remainingSlack_arrival {Θ : Type*} (x : Task Θ) :
    remainingSlack x x.arrivalTime = x.latency := by simp [remainingSlack_def]

/-- Remaining slack decreases as time advances. -/
theorem remainingSlack_anti {Θ : Type*} (x : Task Θ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    remainingSlack x t₂ ≤ remainingSlack x t₁ := by
  rw [remainingSlack_def, remainingSlack_def]; linarith [show (t₁ : ℝ) ≤ t₂ from Nat.cast_le.mpr ht]

/-- Feasible model set $\mathcal{M}_F(x, t) = \{i \in \mathcal{M} : \tau_i^*(x) \le \sigma(x, t)\}$
for task `x` at time `t`. -/
def feasibleModels {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (t : ℕ) : Set M :=
  {i | ∃ τ : ℕ, minServiceTime ψ i x = (τ : WithTop ℕ) ∧ (τ : ℝ) ≤ remainingSlack x t}
/-- Membership characterization for `feasibleModels`. -/
lemma mem_feasibleModels_iff {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (t : ℕ) (i : M) :
    i ∈ feasibleModels ψ x t ↔
      ∃ τ : ℕ, minServiceTime ψ i x = (τ : WithTop ℕ) ∧ (τ : ℝ) ≤ remainingSlack x t := Iff.rfl

/-- As time advances from `t₁` to `t₂`, remaining slack shrinks and `feasibleModels` contracts. -/
theorem feasibleModels_anti {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : feasibleModels ψ x t₂ ⊆ feasibleModels ψ x t₁ :=
  fun _ ⟨τ, hmin, hle⟩ ↦ ⟨τ, hmin, hle.trans (remainingSlack_anti x ht)⟩

/-- A model drops out of `feasibleModels ψ x t` once its minimum service time exceeds
remaining slack. -/
theorem notMem_feasibleModels_of_slack_lt {M Θ : Type*} {ψ : M → Θ → ℕ → ℝ} {x : Task Θ}
    {t : ℕ} {i : M} {τ : ℕ} (hmin : minServiceTime ψ i x = (τ : WithTop ℕ))
    (hlt : remainingSlack x t < (τ : ℝ)) : i ∉ feasibleModels ψ x t := by
  rintro ⟨τ', hmin', hle⟩
  cases WithTop.coe_injective (hmin.symm.trans hmin')
  linarith

/-- Strict contraction of `feasibleModels` when time advances from `t₁` to `t₂` and some model `i`
with finite minimum service time `τ` is feasible at `t₁` but drops out by `t₂`. -/
theorem feasibleModels_ssubset_of_dropout {M Θ : Type*} {ψ : M → Θ → ℕ → ℝ} {x : Task Θ}
    {t₁ t₂ : ℕ} {i : M} {τ : ℕ} (ht : t₁ ≤ t₂)
    (hmin : minServiceTime ψ i x = (τ : WithTop ℕ))
    (hle : (τ : ℝ) ≤ remainingSlack x t₁) (hlt : remainingSlack x t₂ < (τ : ℝ)) :
    feasibleModels ψ x t₂ ⊂ feasibleModels ψ x t₁ :=
  ⟨feasibleModels_anti ψ x ht,
    fun hsub ↦ notMem_feasibleModels_of_slack_lt hmin hlt (hsub ⟨τ, hmin, hle⟩)⟩

/-- At arrival time `x.arrivalTime`, a model is feasible iff $\tau_i^*(x) \le \lambda(x)$. -/
theorem feasibleModels_arrival_iff {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (i : M) :
    i ∈ feasibleModels ψ x x.arrivalTime ↔
      ∃ τ : ℕ, minServiceTime ψ i x = (τ : WithTop ℕ) ∧ (τ : ℝ) ≤ x.latency := by
  simp only [mem_feasibleModels_iff, remainingSlack_arrival]

/-- Effective feasible model set $\{i \in \mathcal{M} : \tau_i^*(x) \le \sigma(x, t) - \xi\}$
when dispatcher latency overhead $\xi$ reduces available slack. -/
def effectiveFeasibleModels {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (t : ℕ) (ξ : ℝ) :
    Set M :=
  {i | ∃ τ : ℕ, minServiceTime ψ i x = (τ : WithTop ℕ) ∧ (τ : ℝ) ≤ remainingSlack x t - ξ}
/-- Membership characterization for `effectiveFeasibleModels`. -/
lemma mem_effectiveFeasibleModels_iff {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (t : ℕ)
    (ξ : ℝ) (i : M) :
    i ∈ effectiveFeasibleModels ψ x t ξ ↔
      ∃ τ : ℕ, minServiceTime ψ i x = (τ : WithTop ℕ) ∧ (τ : ℝ) ≤ remainingSlack x t - ξ :=
  Iff.rfl

/-- Nonnegative dispatcher latency overhead $\xi \ge 0$ shrinks available slack and yields a
subset of `feasibleModels`. -/
theorem feasibleModels_sub_of_overhead {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (t : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) : effectiveFeasibleModels ψ x t ξ ⊆ feasibleModels ψ x t :=
  fun _ ⟨τ, hmin, hle⟩ ↦ ⟨τ, hmin, by linarith⟩

/-! ### Router dispatch, lifecycle partition, and aggregate consumption -/

/-- Per-task routing allocation $(s(x), i(x), \tau(x))$. -/
@[ext]
structure TaskDispatch (M : Type*) where
  /-- Dispatch time slot $s(x)$ at which the task enters processing. -/
  dispatchTime : ℕ
  /-- Selected model index $i(x) \in \mathcal{M}$. -/
  model : M
  /-- Chosen thinking duration $\tau(x) \in \mathbb{N}$. -/
  thinkingTime : ℕ

/-- Feasibility of dispatch `d` for task `x`: non-anticipative dispatch $t_0(x) \le s(x)$,
deadline satisfaction $s(x) + \tau(x) \le t_0(x) + \lambda(x)$, and tolerance satisfaction. -/
def IsFeasibleDispatch {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ)
    (d : TaskDispatch M) : Prop :=
  x.arrivalTime ≤ d.dispatchTime ∧
    (d.dispatchTime : ℝ) + (d.thinkingTime : ℝ) ≤ (x.arrivalTime : ℝ) + x.latency ∧
    MeetsTolerance ψ d.model x d.thinkingTime
/-- Definitional unfolding of `IsFeasibleDispatch`. -/
lemma isFeasibleDispatch_def {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ)
    (d : TaskDispatch M) :
    IsFeasibleDispatch ψ x d ↔
      x.arrivalTime ≤ d.dispatchTime ∧
      (d.dispatchTime : ℝ) + (d.thinkingTime : ℝ) ≤ (x.arrivalTime : ℝ) + x.latency ∧
      MeetsTolerance ψ d.model x d.thinkingTime := Iff.rfl

/-- Equivalence between $s(x) + \tau(x) \le t_0(x) + \lambda(x)$ and $\tau(x) \le \sigma(x, s(x))$.
-/
theorem isFeasibleDispatch_deadline_iff_slack {M Θ : Type*} (x : Task Θ) (d : TaskDispatch M) :
    (d.dispatchTime : ℝ) + (d.thinkingTime : ℝ) ≤ (x.arrivalTime : ℝ) + x.latency ↔
      (d.thinkingTime : ℝ) ≤ remainingSlack x d.dispatchTime := by
  rw [remainingSlack_def]; constructor <;> intro h <;> linarith

/-- Any feasible dispatch selects a model in `feasibleModels ψ x d.dispatchTime`. -/
theorem model_mem_feasibleModels_of_dispatch {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ) (x : Task Θ)
    (d : TaskDispatch M) (hd : IsFeasibleDispatch ψ x d) :
    d.model ∈ feasibleModels ψ x d.dispatchTime := by
  obtain ⟨τ, hcoe, hle⟩ := WithTop.le_coe_iff.mp
    (le_minServiceTime_of_meetsTolerance ψ d.model x hd.2.2)
  exact ⟨τ, hcoe,
    (Nat.cast_le.mpr hle).trans ((isFeasibleDispatch_deadline_iff_slack x d).mp hd.2.1)⟩

/-- Any feasible dispatch selects a model in `feasibleModels ψ x x.arrivalTime`. -/
theorem model_mem_arrival_feasibleModels_of_dispatch {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ)
    (x : Task Θ) (d : TaskDispatch M) (hd : IsFeasibleDispatch ψ x d) :
    d.model ∈ feasibleModels ψ x x.arrivalTime :=
  feasibleModels_anti ψ x hd.1 (model_mem_feasibleModels_of_dispatch ψ x d hd)

/-- Queue membership $x \in \mathcal{Q}(t)$: task `x` has arrived by `t` and has not yet been
dispatched, i.e. $t \in [t_0(x), s(x))$. -/
def IsInQueue {M Θ : Type*} (x : Task Θ) (d : TaskDispatch M) (t : ℕ) : Prop :=
  x.arrivalTime ≤ t ∧ t < d.dispatchTime
/-- Definitional unfolding of `IsInQueue`. -/
lemma isInQueue_def {M Θ : Type*} (x : Task Θ) (d : TaskDispatch M) (t : ℕ) :
    IsInQueue x d t ↔ x.arrivalTime ≤ t ∧ t < d.dispatchTime := Iff.rfl

/-- Active-service membership $x \in \mathcal{S}(t)$: task `x` has arrived by `t` and `t` lies in
its active service interval $[s(x), s(x) + \tau(x))$. -/
def IsInService {M Θ : Type*} (x : Task Θ) (d : TaskDispatch M) (t : ℕ) : Prop :=
  x.arrivalTime ≤ t ∧ d.dispatchTime ≤ t ∧ t < d.dispatchTime + d.thinkingTime
/-- Definitional unfolding of `IsInService`. -/
lemma isInService_def {M Θ : Type*} (x : Task Θ) (d : TaskDispatch M) (t : ℕ) :
    IsInService x d t ↔
      x.arrivalTime ≤ t ∧ d.dispatchTime ≤ t ∧ t < d.dispatchTime + d.thinkingTime := Iff.rfl

instance {M Θ : Type*} (x : Task Θ) (d : TaskDispatch M) (t : ℕ) :
    Decidable (IsInService x d t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A queued task at slot `t` is not in service at slot `t`. -/
theorem isInQueue_not_isInService {M Θ : Type*} {x : Task Θ} {d : TaskDispatch M} {t : ℕ}
    (hq : IsInQueue x d t) : ¬IsInService x d t := by
  rw [isInQueue_def] at hq; rw [isInService_def]; omega

/-- Lifecycle trichotomy after arrival: for $t_0(x) \le s(x)$ and $t_0(x) \le t$, a task is in
exactly one of the queued phase $[t_0(x), s(x))$, the active service phase $[s(x), s(x)+\tau(x))$,
or the completed phase $[s(x)+\tau(x), \infty)$. -/
theorem task_lifecycle_trichotomy {M Θ : Type*} {x : Task Θ} {d : TaskDispatch M} {t : ℕ}
    (ha : x.arrivalTime ≤ d.dispatchTime) (ht : x.arrivalTime ≤ t) :
    (IsInQueue x d t ∧ ¬IsInService x d t ∧ ¬(d.dispatchTime + d.thinkingTime ≤ t)) ∨
    (¬IsInQueue x d t ∧ IsInService x d t ∧ ¬(d.dispatchTime + d.thinkingTime ≤ t)) ∨
    (¬IsInQueue x d t ∧ ¬IsInService x d t ∧ d.dispatchTime + d.thinkingTime ≤ t) := by
  rw [isInQueue_def, isInService_def]
  by_cases h1 : t < d.dispatchTime
  · exact Or.inl ⟨⟨ht, h1⟩, by omega, by omega⟩
  · by_cases h2 : t < d.dispatchTime + d.thinkingTime
    · exact Or.inr (Or.inl ⟨by omega, ⟨ha.trans (Nat.not_lt.mp h1), Nat.not_lt.mp h1, h2⟩,
      by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, Nat.not_lt.mp h2⟩)

/-- Once `x.arrivalTime ≤ d.dispatchTime`, `IsInService x d t` reduces to
`t ∈ [d.dispatchTime, d.dispatchTime + d.thinkingTime)`. -/
theorem isInService_iff_mem_service_interval {M Θ : Type*} {x : Task Θ} {d : TaskDispatch M}
    (ha : x.arrivalTime ≤ d.dispatchTime) (t : ℕ) :
    IsInService x d t ↔ d.dispatchTime ≤ t ∧ t < d.dispatchTime + d.thinkingTime := by
  rw [isInService_def]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨ha.trans h.1, h⟩⟩

/-- Aggregate per-slot energy consumption $C_t$ of a finite batch of tasks under `alloc`, using
the 1-indexed elapsed service slot $t - s(x) + 1$. -/
def aggregateBatchConsumption {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) {n : ℕ}
    (tasks : Fin n → Task Θ) (alloc : Fin n → TaskDispatch M) (t : ℕ) : ℝ :=
  ∑ k : Fin n,
    if (tasks k).arrivalTime ≤ t ∧ (alloc k).dispatchTime ≤ t ∧
        t < (alloc k).dispatchTime + (alloc k).thinkingTime
      then e (alloc k).model (tasks k) (t - (alloc k).dispatchTime + 1) else 0
/-- Definitional unfolding of `aggregateBatchConsumption`. -/
lemma aggregateBatchConsumption_def {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) {n : ℕ}
    (tasks : Fin n → Task Θ) (alloc : Fin n → TaskDispatch M) (t : ℕ) :
    aggregateBatchConsumption e tasks alloc t =
      ∑ k : Fin n,
        if (tasks k).arrivalTime ≤ t ∧ (alloc k).dispatchTime ≤ t ∧
            t < (alloc k).dispatchTime + (alloc k).thinkingTime
          then e (alloc k).model (tasks k) (t - (alloc k).dispatchTime + 1) else 0 := rfl

/-- Nonnegativity of `aggregateBatchConsumption` under nonnegative active slot energy rates. -/
theorem aggregateBatchConsumption_nonneg {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) {n : ℕ}
    (tasks : Fin n → Task Θ) (alloc : Fin n → TaskDispatch M)
    (he : ∀ k u, 1 ≤ u → 0 ≤ e (alloc k).model (tasks k) u) (t : ℕ) :
    0 ≤ aggregateBatchConsumption e tasks alloc t :=
  Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> [exact he k _ (Nat.le_add_left 1 _); exact le_rfl]

/-! ### Arrival-feasible energy benchmark, overhead contraction, and excess energy -/

/-- Minimum energy $E_i^*(x) = \sum_{u=1}^{\tau_i^*(x)} e_i(x, u)$ (defaulting to `0` at `⊤`). -/
noncomputable def modelMinEnergy {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ)
    (i : M) (x : Task Θ) : ℝ :=
  match minServiceTime ψ i x with
  | ⊤ => 0
  | (τ : ℕ) => taskEnergy e i x τ

/-- Evaluation of `modelMinEnergy` when `minServiceTime ψ i x = ↑τ`. -/
theorem modelMinEnergy_of_minServiceTime_eq_coe {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ)
    (ψ : M → Θ → ℕ → ℝ) (i : M) (x : Task Θ) {τ : ℕ}
    (h : minServiceTime ψ i x = (τ : WithTop ℕ)) :
    modelMinEnergy e ψ i x = taskEnergy e i x τ := by rw [modelMinEnergy, h]; rfl

/-- Evaluation of `modelMinEnergy` when `minServiceTime ψ i x = ⊤`. -/
theorem modelMinEnergy_of_minServiceTime_eq_top {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ)
    (ψ : M → Θ → ℕ → ℝ) (i : M) (x : Task Θ) (h : minServiceTime ψ i x = ⊤) :
    modelMinEnergy e ψ i x = 0 := by rw [modelMinEnergy, h]

/-- Nonnegativity of `modelMinEnergy` under nonnegative per-slot energy rates for $u \ge 1$. -/
theorem modelMinEnergy_nonneg {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ)
    (i : M) (x : Task Θ) (he : ∀ u, 1 ≤ u → 0 ≤ e i x u) : 0 ≤ modelMinEnergy e ψ i x := by
  cases h : minServiceTime ψ i x with
  | top => rw [modelMinEnergy_of_minServiceTime_eq_top e ψ i x h]
  | coe τ =>
    rw [modelMinEnergy_of_minServiceTime_eq_coe e ψ i x h]; exact taskEnergy_nonneg e i x he τ

/-- Finset of arrival-feasible models $\mathcal{M}_F(x, t_0(x))$ when `M` is finite. -/
noncomputable def arrivalFeasibleFinset {M Θ : Type*} [Fintype M] (ψ : M → Θ → ℕ → ℝ)
    (x : Task Θ) : Finset M := by
  classical exact Finset.univ.filter fun i ↦ i ∈ feasibleModels ψ x x.arrivalTime
@[simp, grind =]
lemma mem_arrivalFeasibleFinset_iff {M Θ : Type*} [Fintype M] (ψ : M → Θ → ℕ → ℝ)
    (x : Task Θ) (i : M) :
    i ∈ arrivalFeasibleFinset ψ x ↔ i ∈ feasibleModels ψ x x.arrivalTime := by
  classical simp [arrivalFeasibleFinset]

/-- Arrival-feasible minimum energy benchmark $E_{\mathrm{LB}}(x)$ (defaulting to `0` when
no model is arrival-feasible). -/
noncomputable def arrivalFeasibleMinEnergy {M Θ : Type*} [Fintype M] (e : M → Task Θ → ℕ → ℝ)
    (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) : ℝ := by
  classical
  exact if h : (arrivalFeasibleFinset ψ x).Nonempty then
    ((arrivalFeasibleFinset ψ x).image (fun i ↦ modelMinEnergy e ψ i x)).inf' (h.image _) id
  else 0

/-- Nonnegativity of `arrivalFeasibleMinEnergy` under nonnegative per-slot energy rates. -/
theorem arrivalFeasibleMinEnergy_nonneg {M Θ : Type*} [Fintype M] (e : M → Task Θ → ℕ → ℝ)
    (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (he : ∀ i u, 1 ≤ u → 0 ≤ e i x u) :
    0 ≤ arrivalFeasibleMinEnergy e ψ x := by
  classical rw [arrivalFeasibleMinEnergy]; split_ifs with h
  · refine (Finset.le_inf'_iff (h.image fun i ↦ modelMinEnergy e ψ i x) id).mpr fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact modelMinEnergy_nonneg e ψ i x (he i)
  · exact le_rfl

/-- Existence of an arrival-feasible minimizer $i_{\mathrm{LB}}(x)$ when nonempty. -/
theorem exists_arrivalFeasibleBestModel {M Θ : Type*} [Fintype M] (e : M → Task Θ → ℕ → ℝ)
    (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (h : (arrivalFeasibleFinset ψ x).Nonempty) :
    ∃ i ∈ feasibleModels ψ x x.arrivalTime,
      modelMinEnergy e ψ i x = arrivalFeasibleMinEnergy e ψ x := by
  classical
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' (h.image fun i ↦ modelMinEnergy e ψ i x) id
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  refine ⟨i, (mem_arrivalFeasibleFinset_iff ψ x i).mp hi, ?_⟩
  rw [arrivalFeasibleMinEnergy, dite_eq_left h]; exact heq.symm

/-- Every arrival-feasible model has minimum energy at least `arrivalFeasibleMinEnergy e ψ x`. -/
theorem arrivalFeasibleMinEnergy_le_modelMinEnergy {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) {i : M}
    (hi : i ∈ feasibleModels ψ x x.arrivalTime) :
    arrivalFeasibleMinEnergy e ψ x ≤ modelMinEnergy e ψ i x := by
  classical have hi' : i ∈ arrivalFeasibleFinset ψ x := (mem_arrivalFeasibleFinset_iff ψ x i).mpr hi
  rw [arrivalFeasibleMinEnergy, dite_eq_left ⟨i, hi'⟩]
  exact Finset.inf'_le id (Finset.mem_image_of_mem _ hi')

/-- Finset of effective arrival-feasible models after dispatcher latency overhead `ξ`. -/
noncomputable def effectiveArrivalFeasibleFinset {M Θ : Type*} [Fintype M]
    (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (ξ : ℝ) : Finset M := by
  classical exact Finset.univ.filter fun i ↦ i ∈ effectiveFeasibleModels ψ x x.arrivalTime ξ
@[simp, grind =]
lemma mem_effectiveArrivalFeasibleFinset_iff {M Θ : Type*} [Fintype M]
    (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (ξ : ℝ) (i : M) :
    i ∈ effectiveArrivalFeasibleFinset ψ x ξ ↔
      i ∈ effectiveFeasibleModels ψ x x.arrivalTime ξ := by
  classical simp [effectiveArrivalFeasibleFinset]

/-- Under `0 ≤ ξ`, `effectiveArrivalFeasibleFinset ψ x ξ` is a subset of `arrivalFeasibleFinset`.
-/
theorem effectiveArrivalFeasibleFinset_subset {M Θ : Type*} [Fintype M]
    (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    effectiveArrivalFeasibleFinset ψ x ξ ⊆ arrivalFeasibleFinset ψ x :=
  fun i hi ↦ (mem_arrivalFeasibleFinset_iff ψ x i).mpr
    (feasibleModels_sub_of_overhead ψ x x.arrivalTime hξ
      ((mem_effectiveArrivalFeasibleFinset_iff ψ x ξ i).mp hi))

/-- Minimum feasible task energy under dispatcher latency overhead `ξ` (defaulting to `0` when
no model remains feasible). -/
noncomputable def effectiveArrivalFeasibleMinEnergy {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (ξ : ℝ) : ℝ := by
  classical
  exact if h : (effectiveArrivalFeasibleFinset ψ x ξ).Nonempty then
    ((effectiveArrivalFeasibleFinset ψ x ξ).image
      (fun i ↦ modelMinEnergy e ψ i x)).inf' (h.image _) id
  else 0

/-- Nonnegative dispatcher latency overhead `0 ≤ ξ` cannot lower the minimum feasible task energy
whenever an effective feasible model remains. -/
theorem arrivalFeasibleMinEnergy_le_effectiveArrivalFeasibleMinEnergy {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hne : (effectiveArrivalFeasibleFinset ψ x ξ).Nonempty) :
    arrivalFeasibleMinEnergy e ψ x ≤ effectiveArrivalFeasibleMinEnergy e ψ x ξ := by
  classical have hsub := effectiveArrivalFeasibleFinset_subset ψ x hξ
  rw [arrivalFeasibleMinEnergy, dite_eq_left (hne.mono hsub),
    effectiveArrivalFeasibleMinEnergy, dite_eq_left hne]
  refine (Finset.le_inf'_iff (hne.image fun i ↦ modelMinEnergy e ψ i x) id).mpr fun y hy ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.inf'_le id (Finset.mem_image_of_mem _ (hsub hi))

/-- Strict energy inflation under dispatcher latency overhead `0 ≤ ξ`: if every arrival-feasible
minimizer drops out of `effectiveFeasibleModels ψ x x.arrivalTime ξ`, then the minimum feasible
task energy strictly increases. -/
theorem arrivalFeasibleMinEnergy_lt_effectiveArrivalFeasibleMinEnergy {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hne : (effectiveArrivalFeasibleFinset ψ x ξ).Nonempty)
    (hdrop : ∀ i ∈ feasibleModels ψ x x.arrivalTime,
      modelMinEnergy e ψ i x = arrivalFeasibleMinEnergy e ψ x →
        i ∉ effectiveFeasibleModels ψ x x.arrivalTime ξ) :
    arrivalFeasibleMinEnergy e ψ x < effectiveArrivalFeasibleMinEnergy e ψ x ξ := by
  classical
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' (hne.image fun i ↦ modelMinEnergy e ψ i x) id
  obtain ⟨i, hi_eff, rfl⟩ := Finset.mem_image.mp hy
  have hi_eff' := (mem_effectiveArrivalFeasibleFinset_iff ψ x ξ i).mp hi_eff
  have hi_arr := feasibleModels_sub_of_overhead ψ x x.arrivalTime hξ hi_eff'
  rw [effectiveArrivalFeasibleMinEnergy, dite_eq_left hne, heq]
  exact lt_of_le_of_ne (arrivalFeasibleMinEnergy_le_modelMinEnergy e ψ x hi_arr)
    fun h ↦ hdrop i hi_arr h.symm hi_eff'

/-- Per-task excess energy $\Delta E_i^\pi(x) = E_{i(x)}(x, \tau(x)) - E_{\mathrm{LB}}(x)$. -/
noncomputable def perTaskExcessEnergy {M Θ : Type*} [Fintype M] (e : M → Task Θ → ℕ → ℝ)
    (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (d : TaskDispatch M) : ℝ :=
  taskEnergy e d.model x d.thinkingTime - arrivalFeasibleMinEnergy e ψ x

/-- Every feasible dispatch with nonnegative slot energies incurs nonnegative excess energy. -/
theorem perTaskExcessEnergy_nonneg {M Θ : Type*} [Fintype M] (e : M → Task Θ → ℕ → ℝ)
    (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (d : TaskDispatch M) (hd : IsFeasibleDispatch ψ x d)
    (he : ∀ u, 1 ≤ u → 0 ≤ e d.model x u) : 0 ≤ perTaskExcessEnergy e ψ x d := by
  obtain ⟨τ, hcoe, hle⟩ := WithTop.le_coe_iff.mp
    (le_minServiceTime_of_meetsTolerance ψ d.model x hd.2.2)
  have hlb := arrivalFeasibleMinEnergy_le_modelMinEnergy e ψ x
    (model_mem_arrival_feasibleModels_of_dispatch ψ x d hd)
  rw [modelMinEnergy_of_minServiceTime_eq_coe e ψ d.model x hcoe] at hlb
  have hmono := taskEnergy_mono he (show τ ≤ d.thinkingTime from hle)
  rw [perTaskExcessEnergy]; linarith

/-- Per-task excess energy vanishes when the selected model achieves the arrival-feasible lower
bound and is run for its minimum service time. -/
theorem perTaskExcessEnergy_eq_zero_of_optimal {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (x : Task Θ) (d : TaskDispatch M)
    (hmin : minServiceTime ψ d.model x = (d.thinkingTime : WithTop ℕ))
    (hopt : modelMinEnergy e ψ d.model x = arrivalFeasibleMinEnergy e ψ x) :
    perTaskExcessEnergy e ψ x d = 0 := by
  rw [perTaskExcessEnergy, ← modelMinEnergy_of_minServiceTime_eq_coe e ψ d.model x hmin, hopt,
    sub_self]

/-! ### Lumped vs. distributed myopic consumption (`lem:lump_pessimistic`) -/

/-- Lumped-at-arrival myopic consumption at slot `t`. -/
def lumpedMyopicConsumption (K : ℕ → ℕ) (τLB : (t : ℕ) → Fin (K t) → ℕ)
    (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k : Fin (K t), ∑ u ∈ Finset.Icc 1 (τLB t k), eLB t k u
/-- Definitional unfolding of `lumpedMyopicConsumption`. -/
lemma lumpedMyopicConsumption_def (K : ℕ → ℕ) (τLB : (t : ℕ) → Fin (K t) → ℕ)
    (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ) (t : ℕ) :
    lumpedMyopicConsumption K τLB eLB t =
      ∑ k : Fin (K t), ∑ u ∈ Finset.Icc 1 (τLB t k), eLB t k u := rfl

/-- Distributed-in-service myopic consumption at slot `t`. -/
def distributedMyopicConsumption (K : ℕ → ℕ) (τLB : (t : ℕ) → Fin (K t) → ℕ)
    (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (t + 1), ∑ k : Fin (K s),
    if t < s + τLB s k then eLB s k (t - s + 1) else 0
/-- Definitional unfolding of `distributedMyopicConsumption`. -/
lemma distributedMyopicConsumption_def (K : ℕ → ℕ) (τLB : (t : ℕ) → Fin (K t) → ℕ)
    (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ) (t : ℕ) :
    distributedMyopicConsumption K τLB eLB t =
      ∑ s ∈ Finset.range (t + 1), ∑ k : Fin (K s),
        if t < s + τLB s k then eLB s k (t - s + 1) else 0 := rfl

/-- Nonnegativity of `lumpedMyopicConsumption` under nonnegative slot rates for $u \ge 1$. -/
theorem lumpedMyopicConsumption_nonneg (K : ℕ → ℕ) (τLB : (t : ℕ) → Fin (K t) → ℕ)
    (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ) (he : ∀ s k u, 1 ≤ u → 0 ≤ eLB s k u) (t : ℕ) :
    0 ≤ lumpedMyopicConsumption K τLB eLB t :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun u hu ↦ he t k u (Finset.mem_Icc.mp hu).1

/-- Nonnegativity of `distributedMyopicConsumption` under nonnegative slot rates for $u \ge 1$. -/
theorem distributedMyopicConsumption_nonneg (K : ℕ → ℕ) (τLB : (t : ℕ) → Fin (K t) → ℕ)
    (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ) (he : ∀ s k u, 1 ≤ u → 0 ≤ eLB s k u) (t : ℕ) :
    0 ≤ distributedMyopicConsumption K τLB eLB t :=
  Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> [exact he s k _ (Nat.le_add_left 1 _); exact le_rfl]

/-- Exact task-level partial sum identity over $u \in [0, t)$. -/
theorem sum_distributed_slot_indicator (e : ℕ → ℝ) (s t τ : ℕ) :
    ∑ u ∈ Finset.range t, (if s ≤ u ∧ u < s + τ then e (u - s + 1) else 0) =
      ∑ r ∈ Finset.Icc 1 (min (t - s) τ), e r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun u _ ↦ u - s + 1)
    (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
      Nat.le_min] at hu ⊢; omega)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂; omega)
    (fun r hr ↦ ⟨s + r - 1,
      by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.le_min] at hr ⊢; omega,
      by simp only [Finset.mem_Icc, Nat.le_min] at hr; omega⟩)
    (fun _ _ ↦ rfl)

/-- Cumulative aggregate consumption of any batch over `[0, T)` is at most the sum of its per-task
energies. -/
theorem sum_aggregateBatchConsumption_le_sum_taskEnergy {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ)
    {n : ℕ} (tasks : Fin n → Task Θ) (alloc : Fin n → TaskDispatch M)
    (he : ∀ k u, 1 ≤ u → 0 ≤ e (alloc k).model (tasks k) u) (T : ℕ) :
    ∑ t ∈ Finset.range T, aggregateBatchConsumption e tasks alloc t ≤
      ∑ k : Fin n, taskEnergy e (alloc k).model (tasks k) (alloc k).thinkingTime := by
  simp only [aggregateBatchConsumption_def]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc
    _ ≤ ∑ t ∈ Finset.range T,
          (if (alloc k).dispatchTime ≤ t ∧ t < (alloc k).dispatchTime + (alloc k).thinkingTime
            then e (alloc k).model (tasks k) (t - (alloc k).dispatchTime + 1) else 0) :=
      Finset.sum_le_sum fun t _ ↦ by
        split_ifs with h1 h2 h2 <;> [exact le_rfl; exact False.elim (h2 h1.2);
          exact he k _ (Nat.le_add_left 1 _); exact le_rfl]
    _ ≤ taskEnergy e (alloc k).model (tasks k) (alloc k).thinkingTime := by
      rw [sum_distributed_slot_indicator, taskEnergy_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
        fun r hr _ ↦ he k r (Finset.mem_Icc.mp hr).1

/-- Cumulative distributed myopic consumption up to `t` is bounded above by cumulative lumped
myopic consumption up to `t`. -/
theorem sum_distributedMyopicConsumption_le_lumped (K : ℕ → ℕ) (τLB : (t : ℕ) → Fin (K t) → ℕ)
    (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ) (he : ∀ s k u, 1 ≤ u → 0 ≤ eLB s k u) (t : ℕ) :
    ∑ u ∈ Finset.range t, distributedMyopicConsumption K τLB eLB u ≤
      ∑ u ∈ Finset.range t, lumpedMyopicConsumption K τLB eLB u := by
  rw [show ∑ u ∈ Finset.range t, distributedMyopicConsumption K τLB eLB u =
      ∑ s ∈ Finset.range t, ∑ u ∈ Finset.range t, ∑ k : Fin (K s),
        if s ≤ u ∧ u < s + τLB s k then eLB s k (u - s + 1) else 0 by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [distributedMyopicConsumption_def,
      show ∑ s ∈ Finset.range (u + 1), ∑ k : Fin (K s),
        (if u < s + τLB s k then eLB s k (u - s + 1) else 0) =
      ∑ s ∈ Finset.range (u + 1), ∑ k : Fin (K s),
        (if s ≤ u ∧ u < s + τLB s k then eLB s k (u - s + 1) else 0) from
      Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), true_and]]
    exact Finset.sum_subset (Finset.range_subset_range.mpr (Finset.mem_range.mp hu))
      fun s _ hnot ↦ Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)) hnot]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [Finset.sum_comm, lumpedMyopicConsumption_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [sum_distributed_slot_indicator]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
    fun r hr _ ↦ he s k r (Finset.mem_Icc.mp hr).1

/-- Lemma 1 (`lem:lump_pessimistic`, part 1): pathwise battery level under lumped myopic
consumption is at most that under distributed myopic consumption at every slot `t`. -/
theorem lumpedMyopic_battery_le_distributed (B₀ : ℝ) (R : ℕ → ℝ) (K : ℕ → ℕ)
    (τLB : (t : ℕ) → Fin (K t) → ℕ) (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ)
    (he : ∀ s k u, 1 ≤ u → 0 ≤ eLB s k u) (t : ℕ) :
    uncontrolledBattery B₀ R (lumpedMyopicConsumption K τLB eLB) t ≤
      uncontrolledBattery B₀ R (distributedMyopicConsumption K τLB eLB) t := by
  rw [uncontrolledBattery_eq_add_sub_sum, uncontrolledBattery_eq_add_sub_sum]
  exact sub_le_sub_left (sum_distributedMyopicConsumption_le_lumped K τLB eLB he t) _

/-- Lemma 1 (`lem:lump_pessimistic`, part 2): cumulative deficit under distributed myopic
consumption is at most that under lumped myopic consumption for every horizon `T`. -/
theorem distributedMyopic_deficit_le_lumped (B₀ : ℝ) (R : ℕ → ℝ) (K : ℕ → ℕ)
    (τLB : (t : ℕ) → Fin (K t) → ℕ) (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ)
    (he : ∀ s k u, 1 ≤ u → 0 ≤ eLB s k u) (T : ℕ) :
    cumulativeDeficit B₀ R (distributedMyopicConsumption K τLB eLB) T ≤
      cumulativeDeficit B₀ R (lumpedMyopicConsumption K τLB eLB) T :=
  (cumulativeDeficit_le_iff B₀ R (distributedMyopicConsumption K τLB eLB) T
    (cumulativeDeficit_nonneg B₀ R (lumpedMyopicConsumption K τLB eLB) T)).mpr fun t ht ↦
    (neg_le_neg (lumpedMyopic_battery_le_distributed B₀ R K τLB eLB he t)).trans
      (neg_uncontrolledBattery_le_cumulativeDeficit B₀ R (lumpedMyopicConsumption K τLB eLB) ht)

/-- Bridge from arrival-feasible model selection to the lumped myopic process. -/
theorem exists_arrivalFeasible_myopic_schedule {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (K : ℕ → ℕ)
    (tasks : (t : ℕ) → Fin (K t) → Task Θ)
    (harr : ∀ t k, (tasks t k).arrivalTime = t)
    (hne : ∀ t k, (arrivalFeasibleFinset ψ (tasks t k)).Nonempty)
    (he : ∀ i x u, 1 ≤ u → 0 ≤ e i x u) :
    ∃ (τLB : (t : ℕ) → Fin (K t) → ℕ) (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ),
      (∀ s k u, 1 ≤ u → 0 ≤ eLB s k u) ∧
      (∀ t, lumpedMyopicConsumption K τLB eLB t =
        ∑ k : Fin (K t), arrivalFeasibleMinEnergy e ψ (tasks t k)) ∧
      (∀ B₀ R T,
        cumulativeDeficit B₀ R (distributedMyopicConsumption K τLB eLB) T ≤
          cumulativeDeficit B₀ R (lumpedMyopicConsumption K τLB eLB) T) := by
  classical
  have hchoice : ∀ (t : ℕ) (k : Fin (K t)),
      ∃ (i : M) (τ : ℕ), minServiceTime ψ i (tasks t k) = (τ : WithTop ℕ) ∧
        taskEnergy e i (tasks t k) τ = arrivalFeasibleMinEnergy e ψ (tasks t k) := by
    intro t k; obtain ⟨i, hi, heq⟩ := exists_arrivalFeasibleBestModel e ψ (tasks t k) (hne t k)
    rw [harr t k, mem_feasibleModels_iff] at hi; obtain ⟨τ, hmin, _⟩ := hi
    exact ⟨i, τ, hmin,
      (modelMinEnergy_of_minServiceTime_eq_coe e ψ i (tasks t k) hmin).symm.trans heq⟩
  choose iLB τLB hmin hE using hchoice
  exact ⟨τLB, fun t k u ↦ e (iLB t k) (tasks t k) u, fun s k u hu ↦ he (iLB s k) (tasks s k) u hu,
    fun t ↦ Finset.sum_congr rfl fun k _ ↦ hE t k,
    fun B₀ R T ↦ distributedMyopic_deficit_le_lumped B₀ R K τLB
      (fun t k u ↦ e (iLB t k) (tasks t k) u) (fun s k u hu ↦ he (iLB s k) (tasks s k) u hu) T⟩

/-! ### Policy-independent lower bound on cumulative and average consumption -/

/-- Total active-service energy consumption $C_u$ at slot `u` across all arriving task batches
`tasks s k` ($s \le u$) under dispatch policy `alloc`. -/
def streamServiceConsumption {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (K : ℕ → ℕ)
    (tasks : (t : ℕ) → Fin (K t) → Task Θ) (alloc : (t : ℕ) → Fin (K t) → TaskDispatch M)
    (u : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (u + 1), ∑ k : Fin (K s),
    if IsInService (tasks s k) (alloc s k) u then
      e (alloc s k).model (tasks s k) (u - (alloc s k).dispatchTime + 1) else 0
/-- Definitional unfolding of `streamServiceConsumption`. -/
lemma streamServiceConsumption_def {M Θ : Type*} (e : M → Task Θ → ℕ → ℝ) (K : ℕ → ℕ)
    (tasks : (t : ℕ) → Fin (K t) → Task Θ) (alloc : (t : ℕ) → Fin (K t) → TaskDispatch M)
    (u : ℕ) :
    streamServiceConsumption e K tasks alloc u =
      ∑ s ∈ Finset.range (u + 1), ∑ k : Fin (K s),
        if IsInService (tasks s k) (alloc s k) u then
          e (alloc s k).model (tasks s k) (u - (alloc s k).dispatchTime + 1) else 0 := rfl

/-- Distributed myopic per-slot consumption coincides with `streamServiceConsumption` under
immediate-on-arrival dispatch `⟨s, iLB s k, τLB s k⟩` whenever
`eLB s k r = e (iLB s k) (tasks s k) r`. -/
theorem distributedMyopicConsumption_eq_streamServiceConsumption {M Θ : Type*}
    (e : M → Task Θ → ℕ → ℝ) (K : ℕ → ℕ) (tasks : (t : ℕ) → Fin (K t) → Task Θ)
    (iLB : (t : ℕ) → Fin (K t) → M) (τLB : (t : ℕ) → Fin (K t) → ℕ)
    (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ)
    (harr : ∀ s k, (tasks s k).arrivalTime = s)
    (heLB : ∀ s k r, eLB s k r = e (iLB s k) (tasks s k) r) (u : ℕ) :
    distributedMyopicConsumption K τLB eLB u =
      streamServiceConsumption e K tasks (fun s k ↦ ⟨s, iLB s k, τLB s k⟩) u := by
  rw [distributedMyopicConsumption_def, streamServiceConsumption_def]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hsu : s ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  simp only [isInService_def, harr, hsu, true_and, heLB]

/-- Policy-independent cumulative consumption lower bound: if every arriving task `(s, k)` has
`(tasks s k).arrivalTime = s`, feasible dispatch, and latency at most `Λ`, then every task arriving
before cutoff `M_cut` completes by `M_cut + Λ ≤ T`, so cumulative consumption over `[0, T)` is at
least `∑ s ∈ Finset.range M_cut, ∑ k, arrivalFeasibleMinEnergy e ψ (tasks s k)`. -/
theorem sum_arrivalFeasibleMinEnergy_le_sum_streamServiceConsumption {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (K : ℕ → ℕ)
    (tasks : (t : ℕ) → Fin (K t) → Task Θ) (alloc : (t : ℕ) → Fin (K t) → TaskDispatch M)
    (Λ : ℕ) (harr : ∀ s k, (tasks s k).arrivalTime = s)
    (hfeas : ∀ s k, IsFeasibleDispatch ψ (tasks s k) (alloc s k))
    (hlat : ∀ s k, (tasks s k).latency ≤ (Λ : ℝ))
    (he : ∀ i x r, 1 ≤ r → 0 ≤ e i x r) (T M_cut : ℕ) (hcut : M_cut + Λ ≤ T) :
    ∑ s ∈ Finset.range M_cut, ∑ k : Fin (K s), arrivalFeasibleMinEnergy e ψ (tasks s k) ≤
      ∑ u ∈ Finset.range T, streamServiceConsumption e K tasks alloc u := by
  rw [show ∑ u ∈ Finset.range T, streamServiceConsumption e K tasks alloc u =
      ∑ s ∈ Finset.range T, ∑ u ∈ Finset.range T, ∑ k : Fin (K s),
        if IsInService (tasks s k) (alloc s k) u then
          e (alloc s k).model (tasks s k) (u - (alloc s k).dispatchTime + 1) else 0 by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_subset
      (Finset.range_subset_range.mpr (Finset.mem_range.mp hu))
      fun s _ hnot ↦ Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hsrv ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (harr s k ▸ hsrv.1))) hnot]
  refine (Finset.sum_le_sum fun s hs ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact he _ _ _ (Nat.le_add_left 1 _); exact le_rfl])
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hd := hfeas s k
  have hfin : (alloc s k).dispatchTime + (alloc s k).thinkingTime ≤ T := by
    have h1 := hd.2.1; have h2 := hlat s k
    have h3 : ((tasks s k).arrivalTime : ℝ) = (s : ℝ) := by exact_mod_cast harr s k
    have hcast : (((alloc s k).dispatchTime + (alloc s k).thinkingTime : ℕ) : ℝ) ≤
        ((s + Λ : ℕ) : ℝ) := by push_cast; linarith
    exact (Nat.cast_le.mp hcast).trans (by have := Finset.mem_range.mp hs; omega)
  simp_rw [isInService_iff_mem_service_interval hd.1]
  rw [sum_distributed_slot_indicator, Nat.min_eq_right (by omega), ← taskEnergy_def]
  have hexcess := perTaskExcessEnergy_nonneg e ψ (tasks s k) (alloc s k) hd
    (he (alloc s k).model (tasks s k)); rw [perTaskExcessEnergy] at hexcess; linarith

/-- Policy-independent lower bound on the finite-horizon average energy consumption rate. -/
theorem avg_arrivalFeasibleMinEnergy_le_avg_streamServiceConsumption {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (K : ℕ → ℕ)
    (tasks : (t : ℕ) → Fin (K t) → Task Θ) (alloc : (t : ℕ) → Fin (K t) → TaskDispatch M)
    (Λ : ℕ) (harr : ∀ s k, (tasks s k).arrivalTime = s)
    (hfeas : ∀ s k, IsFeasibleDispatch ψ (tasks s k) (alloc s k))
    (hlat : ∀ s k, (tasks s k).latency ≤ (Λ : ℝ))
    (he : ∀ i x r, 1 ≤ r → 0 ≤ e i x r) (T M_cut : ℕ) (hcut : M_cut + Λ ≤ T) :
    (∑ s ∈ Finset.range M_cut, ∑ k : Fin (K s), arrivalFeasibleMinEnergy e ψ (tasks s k)) /
        (T : ℝ) ≤
      (∑ u ∈ Finset.range T, streamServiceConsumption e K tasks alloc u) / (T : ℝ) :=
  div_le_div_of_nonneg_right
    (sum_arrivalFeasibleMinEnergy_le_sum_streamServiceConsumption e ψ K tasks alloc Λ
      harr hfeas hlat he T M_cut hcut) (Nat.cast_nonneg T)

/-! ### Concrete non-vacuity witness -/

/-- Concrete 2-model, 2-slot non-vacuity witness instantiating well-formed tasks, shrinking
feasible model sets, strictly positive per-task excess energy, and strict inequalities in Lemma 1
(`lem:lump_pessimistic`). -/
theorem exists_routing_myopic_witness :
    ∃ (ψ : Fin 2 → ℕ → ℕ → ℝ) (e : Fin 2 → Task ℕ → ℕ → ℝ)
      (x₀ x₁ : Task ℕ) (d₀ d₁ : TaskDispatch (Fin 2))
      (K : ℕ → ℕ) (τLB : (t : ℕ) → Fin (K t) → ℕ)
      (eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ) (B₀ : ℝ) (R : ℕ → ℝ),
      IsWellFormedTask x₀ ∧ IsWellFormedTask x₁ ∧
      (∀ i x u, 1 ≤ u → 0 ≤ e i x u) ∧
      (0 : Fin 2) ∈ feasibleModels ψ x₀ 0 ∧
      (1 : Fin 2) ∈ feasibleModels ψ x₀ 0 ∧
      (0 : Fin 2) ∉ feasibleModels ψ x₀ 1 ∧
      (1 : Fin 2) ∈ feasibleModels ψ x₀ 1 ∧
      IsFeasibleDispatch ψ x₀ d₀ ∧ IsFeasibleDispatch ψ x₀ d₁ ∧
      0 < perTaskExcessEnergy e ψ x₀ d₀ ∧
      perTaskExcessEnergy e ψ x₀ d₁ = 0 ∧
      (∀ s k u, 1 ≤ u → 0 ≤ eLB s k u) ∧
      lumpedMyopicConsumption K τLB eLB 1 < distributedMyopicConsumption K τLB eLB 1 ∧
      uncontrolledBattery B₀ R (lumpedMyopicConsumption K τLB eLB) 1 <
        uncontrolledBattery B₀ R (distributedMyopicConsumption K τLB eLB) 1 ∧
      cumulativeDeficit B₀ R (distributedMyopicConsumption K τLB eLB) 2 <
        cumulativeDeficit B₀ R (lumpedMyopicConsumption K τLB eLB) 2 := by
  let ψ : Fin 2 → ℕ → ℕ → ℝ := fun i _ τ ↦
    if i = 0 then (if 3 ≤ τ then (4 / 5 : ℝ) else (1 / 2 : ℝ))
    else (if 2 ≤ τ then (4 / 5 : ℝ) else (1 / 2 : ℝ))
  let e : Fin 2 → Task ℕ → ℕ → ℝ := fun _ x _ ↦ if x.descriptor = 0 then 2 else 1
  let x₀ : Task ℕ := ⟨0, 3, (1 / 4 : ℝ), 0⟩; let x₁ : Task ℕ := ⟨1, 2, (1 / 4 : ℝ), 1⟩
  let d₀ : TaskDispatch (Fin 2) := ⟨0, 0, 3⟩; let d₁ : TaskDispatch (Fin 2) := ⟨0, 1, 2⟩
  let K : ℕ → ℕ := fun t ↦ if t ≤ 1 then 1 else 0
  let τLB : (t : ℕ) → Fin (K t) → ℕ := fun _ _ ↦ 2
  let eLB : (t : ℕ) → Fin (K t) → ℕ → ℝ := fun t _ u ↦ if t = 0 then e 1 x₀ u else e 1 x₁ u
  let B₀ : ℝ := 1; let R : ℕ → ℝ := fun _ ↦ 1
  have hmin0 : minServiceTime ψ 0 x₀ = (3 : WithTop ℕ) :=
    (minServiceTime_eq_coe_iff ψ 0 x₀ 3).mpr ⟨by simp [meetsTolerance_def, ψ, x₀]; norm_num,
      fun τ' hτ' ↦ by simp only [meetsTolerance_def, ψ, x₀]; split_ifs <;> norm_num <;> omega⟩
  have hmin1 : minServiceTime ψ 1 x₀ = (2 : WithTop ℕ) :=
    (minServiceTime_eq_coe_iff ψ 1 x₀ 2).mpr ⟨by simp [meetsTolerance_def, ψ, x₀]; norm_num,
      fun τ' hτ' ↦ by simp only [meetsTolerance_def, ψ, x₀]; split_ifs <;> norm_num <;> omega⟩
  have hEmin : arrivalFeasibleMinEnergy e ψ x₀ = 4 := by
    classical
    have hfin : arrivalFeasibleFinset ψ x₀ = {0, 1} := by
      ext i; rw [mem_arrivalFeasibleFinset_iff, mem_feasibleModels_iff, remainingSlack_arrival]
      fin_cases i
      · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨3, hmin0, by norm_num [x₀]⟩⟩
      · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨2, hmin1, by norm_num [x₀]⟩⟩
    have hm0 : modelMinEnergy e ψ 0 x₀ = 6 := by
      rw [modelMinEnergy_of_minServiceTime_eq_coe e ψ 0 x₀ hmin0]; simp [taskEnergy_succ, e, x₀]
      norm_num
    have hm1 : modelMinEnergy e ψ 1 x₀ = 4 := by
      rw [modelMinEnergy_of_minServiceTime_eq_coe e ψ 1 x₀ hmin1]; simp [taskEnergy_succ, e, x₀]
      norm_num
    simp [arrivalFeasibleMinEnergy, hfin, hm0, hm1]; norm_num
  have h1in1 : (1 : Fin 2) ∈ feasibleModels ψ x₀ 1 :=
    ⟨2, hmin1, by norm_num [remainingSlack_def, x₀]⟩
  exact ⟨ψ, e, x₀, x₁, d₀, d₁, K, τLB, eLB, B₀, R,
    by simp [isWellFormedTask_def, x₀]; norm_num, by simp [isWellFormedTask_def, x₁]; norm_num,
    fun i x u _ ↦ by simp only [e]; split_ifs <;> norm_num,
    ⟨3, hmin0, by norm_num [remainingSlack_def, x₀]⟩,
    feasibleModels_anti ψ x₀ (Nat.zero_le 1) h1in1,
    by rintro ⟨τ, hτ, hle⟩; cases WithTop.coe_injective (hmin0.symm.trans hτ)
       norm_num [remainingSlack_def, x₀] at hle, h1in1,
    by simp only [isFeasibleDispatch_def, meetsTolerance_def, ψ, x₀, d₀]; norm_num,
    by simp only [isFeasibleDispatch_def, meetsTolerance_def, ψ, x₀, d₁]; norm_num,
    by rw [perTaskExcessEnergy, hEmin]; simp [taskEnergy_succ, d₀, e, x₀]; norm_num,
    by rw [perTaskExcessEnergy, hEmin]; simp [taskEnergy_succ, d₁, e, x₀]; norm_num,
    fun s k u _ ↦ by simp only [eLB, e]; split_ifs <;> norm_num,
    by simp [lumpedMyopicConsumption_def, distributedMyopicConsumption_def, K, τLB, eLB, e, x₀, x₁,
         Finset.sum_range_succ],
    by simp [uncontrolledBattery_succ, uncontrolledBattery_zero, lumpedMyopicConsumption_def,
         distributedMyopicConsumption_def, K, τLB, eLB, e, x₀, B₀, R],
    by simp [cumulativeDeficit_def, runningMinBattery_zero, uncontrolledBattery_succ,
         uncontrolledBattery_zero, lumpedMyopicConsumption_def, distributedMyopicConsumption_def,
         K, τLB, eLB, e, x₀, x₁, B₀, R, Finset.sum_range_succ]; norm_num⟩

end Papers.arxiv_2601_00823
