module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.Linarith

/-!
# Heterogeneous DAG Scheduling Problem and Feasibility

Formalization of the heterogeneous DAG scheduling problem, feasible schedules, makespan objective,
and transitive-edge redundancy invariance from Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and
Zaiwen Wen, *A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

1. **Problem formulation**: `Problem`, `Problem.IsWellFormed`, `Problem.actualTime`,
   `Problem.actualTime_pos`, `Problem.actualTime_nonneg`.
2. **Schedules, active tasks, feasibility, and makespan**: `Schedule`, `Schedule.endTime`,
   `runningTasks`, `mem_runningTasks`, `IsFeasibleSchedule`, `makespan`, `endTime_le_makespan`,
   `makespan_le_iff`, `exists_endTime_eq_makespan`, `makespan_nonneg`.
3. **Transitive-edge redundancy invariance**: `removeEdge`, `removeEdge_isWellFormed`,
   `removeEdge_isFeasibleSchedule_iff`.

## Main declarations

- `Papers.arxiv_2603_23249.Problem`, `Papers.arxiv_2603_23249.Problem.IsWellFormed`,
  `Papers.arxiv_2603_23249.Problem.actualTime`
- `Papers.arxiv_2603_23249.Schedule`, `Papers.arxiv_2603_23249.Schedule.endTime`,
  `Papers.arxiv_2603_23249.runningTasks`, `Papers.arxiv_2603_23249.IsFeasibleSchedule`,
  `Papers.arxiv_2603_23249.makespan`
- `Papers.arxiv_2603_23249.removeEdge`,
  `Papers.arxiv_2603_23249.removeEdge_isFeasibleSchedule_iff`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 2.1, eq. (1): `Problem`, `Problem.IsWellFormed`, `Problem.actualTime`, `Schedule`,
    `Schedule.endTime`, `runningTasks`, `IsFeasibleSchedule`, `makespan`.
  - Appendix F.1 (line 1817): `removeEdge`, `removeEdge_isFeasibleSchedule_iff`.

## Formalization notes

- **Active-task window upper bound (Section 2.1, eq. (1) and Appendix A.1, eq. (9))**: the source
  defines $F(\tau, c) := \{v \in V \mid c(v) = c,\, s(v) \le \tau < t_{\mathrm{act}}(v, c(v))\}$,
  omitting the start-time offset $s(v) +$ in the upper bound; the mathematically intended active
  execution interval for task $v$ is $[s(v),\, s(v) + t_{\mathrm{act}}(v, c(v)))$, formalized in
  `runningTasks` via `x.start v ≤ τ ∧ τ < x.endTime P v`.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section ProblemAndSchedule

variable {V C : Type*} {r : ℕ}

/-- An instance of the heterogeneous DAG scheduling problem, specifying a task dependency digraph
`dag`, positive base task processing times `baseTime`, per-task resource demands `demand`,
per-pool resource capacities `capacity`, and task-to-pool compatibility coefficients `compat`. -/
@[ext] structure Problem (V C : Type*) (r : ℕ) where
  /-- Directed task dependency graph (`(u, v)` means `u` must complete before `v` starts). -/
  dag : Digraph V
  /-- Base processing time of each task before compatibility scaling. -/
  baseTime : V → ℝ
  /-- Resource demand vector of each task across `r` resource types. -/
  demand : V → Fin r → ℝ
  /-- Resource capacity vector of each pool across `r` resource types. -/
  capacity : C → Fin r → ℝ
  /-- Compatibility coefficient between each task and each resource pool (`0` if incompatible). -/
  compat : V → C → ℝ

/-- A scheduling instance `P` is well-formed if its dependency digraph is acyclic, all base
processing times are strictly positive, and all demands, capacities, and compatibilities are
nonnegative. -/
@[expose] def Problem.IsWellFormed (P : Problem V C r) : Prop :=
  P.dag.IsAcyclic ∧ (∀ v : V, 0 < P.baseTime v) ∧ (∀ (v : V) (l : Fin r), 0 ≤ P.demand v l) ∧
    (∀ (c : C) (l : Fin r), 0 ≤ P.capacity c l) ∧ (∀ (v : V) (c : C), 0 ≤ P.compat v c)

lemma Problem.isWellFormed_def (P : Problem V C r) :
    P.IsWellFormed = (P.dag.IsAcyclic ∧ (∀ v : V, 0 < P.baseTime v) ∧
      (∀ (v : V) (l : Fin r), 0 ≤ P.demand v l) ∧ (∀ (c : C) (l : Fin r), 0 ≤ P.capacity c l) ∧
      (∀ (v : V) (c : C), 0 ≤ P.compat v c)) := rfl

@[simp, grind =] theorem Problem.isWellFormed_iff {P : Problem V C r} :
    P.IsWellFormed ↔ P.dag.IsAcyclic ∧ (∀ v : V, 0 < P.baseTime v) ∧
      (∀ (v : V) (l : Fin r), 0 ≤ P.demand v l) ∧ (∀ (c : C) (l : Fin r), 0 ≤ P.capacity c l) ∧
      (∀ (v : V) (c : C), 0 ≤ P.compat v c) := .rfl

/-- The dependency digraph of a well-formed scheduling instance is acyclic. -/
theorem Problem.IsWellFormed.isAcyclic {P : Problem V C r} (hP : P.IsWellFormed) :
    P.dag.IsAcyclic := hP.1

/-- Every task in a well-formed scheduling instance has strictly positive base processing time. -/
theorem Problem.IsWellFormed.baseTime_pos {P : Problem V C r} (hP : P.IsWellFormed) (v : V) :
    0 < P.baseTime v := hP.2.1 v

/-- Every resource demand in a well-formed scheduling instance is nonnegative. -/
theorem Problem.IsWellFormed.demand_nonneg {P : Problem V C r} (hP : P.IsWellFormed)
    (v : V) (l : Fin r) : 0 ≤ P.demand v l := hP.2.2.1 v l

/-- Every resource pool capacity in a well-formed scheduling instance is nonnegative. -/
theorem Problem.IsWellFormed.capacity_nonneg {P : Problem V C r} (hP : P.IsWellFormed)
    (c : C) (l : Fin r) : 0 ≤ P.capacity c l := hP.2.2.2.1 c l

/-- Every compatibility coefficient in a well-formed scheduling instance is nonnegative. -/
theorem Problem.IsWellFormed.compat_nonneg {P : Problem V C r} (hP : P.IsWellFormed)
    (v : V) (c : C) : 0 ≤ P.compat v c := hP.2.2.2.2 v c

/-- Actual processing time `t_act(v, c) = baseTime(v) / compat(v, c)` of task `v` on pool `c`. -/
@[expose] noncomputable def Problem.actualTime (P : Problem V C r) (v : V) (c : C) : ℝ :=
  P.baseTime v / P.compat v c

lemma Problem.actualTime_def (P : Problem V C r) (v : V) (c : C) :
    P.actualTime v c = P.baseTime v / P.compat v c := rfl

/-- Actual processing time is strictly positive whenever base time and compatibility are strictly
positive. -/
theorem Problem.actualTime_pos (P : Problem V C r) {v : V} {c : C}
    (ht : 0 < P.baseTime v) (hc : 0 < P.compat v c) : 0 < P.actualTime v c := div_pos ht hc

/-- Actual processing time is nonnegative whenever base time and compatibility are nonnegative. -/
theorem Problem.actualTime_nonneg (P : Problem V C r) {v : V} {c : C}
    (ht : 0 ≤ P.baseTime v) (hc : 0 ≤ P.compat v c) : 0 ≤ P.actualTime v c := div_nonneg ht hc

/-- A schedule assigning each task `v` a start time `start v` and a resource pool `pool v`. -/
@[ext] structure Schedule (V C : Type*) where
  /-- Start time of each task. -/
  start : V → ℝ
  /-- Assigned resource pool of each task. -/
  pool : V → C

/-- Completion time `start(v) + actualTime(v, pool(v))` of task `v` under schedule `x`. -/
@[expose] noncomputable def Schedule.endTime (P : Problem V C r) (x : Schedule V C) (v : V) : ℝ :=
  x.start v + P.actualTime v (x.pool v)

lemma Schedule.endTime_def (P : Problem V C r) (x : Schedule V C) (v : V) :
    x.endTime P v = x.start v + P.actualTime v (x.pool v) := rfl

/-- The finite set of tasks actively running on pool `c` at time `τ`, i.e., tasks `v` assigned to
`c` with `x.start v ≤ τ < x.endTime P v`. -/
@[expose] noncomputable def runningTasks [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) (τ : ℝ) (c : C) : Finset V :=
  @Finset.filter V (fun v ↦ x.pool v = c ∧ x.start v ≤ τ ∧ τ < x.endTime P v)
    (fun v ↦ @instDecidableAnd _ _ (decEq (x.pool v) c)
      (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))
    Finset.univ

lemma runningTasks_def [Fintype V] [DecidableEq C] (P : Problem V C r) (x : Schedule V C)
    (τ : ℝ) (c : C) :
    runningTasks P x τ c =
      @Finset.filter V (fun v ↦ x.pool v = c ∧ x.start v ≤ τ ∧ τ < x.endTime P v)
        (fun v ↦ @instDecidableAnd _ _ (decEq (x.pool v) c)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))
        Finset.univ := rfl

@[simp, grind =] theorem mem_runningTasks [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) (τ : ℝ) (c : C) (v : V) :
    v ∈ runningTasks P x τ c ↔ x.pool v = c ∧ x.start v ≤ τ ∧ τ < x.endTime P v := by
  simp [runningTasks]

/-- Feasibility predicate for a schedule `x` on instance `P`: precedence constraints along
`P.dag`, cumulative resource capacity constraints at all `τ ≥ 0`, strict task-pool compatibility,
and nonnegative start times. -/
@[expose] def IsFeasibleSchedule [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) : Prop :=
  (∀ u v : V, P.dag.Adj u v → x.endTime P u ≤ x.start v) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
      ∑ v ∈ runningTasks P x τ c, P.demand v l ≤ P.capacity c l) ∧
    (∀ v : V, 0 < P.compat v (x.pool v)) ∧ (∀ v : V, 0 ≤ x.start v)

lemma isFeasibleSchedule_def [Fintype V] [DecidableEq C] (P : Problem V C r) (x : Schedule V C) :
    IsFeasibleSchedule P x = ((∀ u v : V, P.dag.Adj u v → x.endTime P u ≤ x.start v) ∧
      (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
        ∑ v ∈ runningTasks P x τ c, P.demand v l ≤ P.capacity c l) ∧
      (∀ v : V, 0 < P.compat v (x.pool v)) ∧ (∀ v : V, 0 ≤ x.start v)) := rfl

@[simp, grind =] theorem isFeasibleSchedule_iff [Fintype V] [DecidableEq C]
    {P : Problem V C r} {x : Schedule V C} :
    IsFeasibleSchedule P x ↔ (∀ u v : V, P.dag.Adj u v → x.endTime P u ≤ x.start v) ∧
      (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
        ∑ v ∈ runningTasks P x τ c, P.demand v l ≤ P.capacity c l) ∧
      (∀ v : V, 0 < P.compat v (x.pool v)) ∧ (∀ v : V, 0 ≤ x.start v) := .rfl

/-- Precedence inequality for a feasible schedule along any dependency arc. -/
theorem IsFeasibleSchedule.prec [Fintype V] [DecidableEq C] {P : Problem V C r} {x : Schedule V C}
    (hx : IsFeasibleSchedule P x) {u v : V} (hadj : P.dag.Adj u v) :
    x.endTime P u ≤ x.start v := hx.1 u v hadj

/-- Resource capacity bound at any nonnegative time `τ` for a feasible schedule. -/
theorem IsFeasibleSchedule.cap [Fintype V] [DecidableEq C] {P : Problem V C r} {x : Schedule V C}
    (hx : IsFeasibleSchedule P x) {τ : ℝ} (hτ : 0 ≤ τ) (c : C) (l : Fin r) :
    ∑ v ∈ runningTasks P x τ c, P.demand v l ≤ P.capacity c l := hx.2.1 τ hτ c l

/-- Strict task-pool compatibility for every task in a feasible schedule. -/
theorem IsFeasibleSchedule.compat_pos [Fintype V] [DecidableEq C] {P : Problem V C r}
    {x : Schedule V C} (hx : IsFeasibleSchedule P x) (v : V) :
    0 < P.compat v (x.pool v) := hx.2.2.1 v

/-- Nonnegativity of start times for every task in a feasible schedule. -/
theorem IsFeasibleSchedule.start_nonneg [Fintype V] [DecidableEq C] {P : Problem V C r}
    {x : Schedule V C} (hx : IsFeasibleSchedule P x) (v : V) : 0 ≤ x.start v := hx.2.2.2 v

/-- Makespan of a schedule `x` on instance `P`, defined as the maximum completion time across all
tasks (or `0` when the task set is empty). -/
noncomputable def makespan [Fintype V] (P : Problem V C r) (x : Schedule V C) : ℝ :=
  @dite ℝ (Nonempty V) (Classical.propDecidable _)
    (fun _ ↦ (Finset.univ.image (x.endTime P)).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
    (fun _ ↦ 0)

lemma makespan_def [Fintype V] (P : Problem V C r) (x : Schedule V C) :
    makespan P x =
      @dite ℝ (Nonempty V) (Classical.propDecidable _)
        (fun _ ↦ (Finset.univ.image (x.endTime P)).max'
          (Finset.image_nonempty.mpr Finset.univ_nonempty))
        (fun _ ↦ 0) := by
  rw [makespan]

/-- Every task's completion time is bounded above by the makespan. -/
theorem endTime_le_makespan [Fintype V] (P : Problem V C r) (x : Schedule V C) (v : V) :
    x.endTime P v ≤ makespan P x := by
  rw [makespan_def, dite_eq_left ⟨v⟩]
  exact Finset.le_max' (Finset.univ.image (x.endTime P)) (x.endTime P v)
    (Finset.mem_image_of_mem (x.endTime P) (Finset.mem_univ v))

/-- On a nonempty task set, `makespan P x ≤ t` holds if and only if every task completes by `t`.
-/
theorem makespan_le_iff [Fintype V] [Nonempty V] (P : Problem V C r) (x : Schedule V C) (t : ℝ) :
    makespan P x ≤ t ↔ ∀ v : V, x.endTime P v ≤ t := by
  rw [makespan_def, dite_eq_left ‹Nonempty V›, Finset.max'_le_iff]; simp

/-- On a nonempty task set, some task achieves the makespan as its completion time. -/
theorem exists_endTime_eq_makespan [Fintype V] [Nonempty V] (P : Problem V C r) (x : Schedule V C) :
    ∃ v : V, x.endTime P v = makespan P x := by
  rw [makespan_def, dite_eq_left ‹Nonempty V›]
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image (x.endTime P))
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
  exact ⟨v, hv⟩

/-- The makespan of any feasible schedule on a well-formed instance is nonnegative. -/
theorem makespan_nonneg [Fintype V] [DecidableEq C] {P : Problem V C r} {x : Schedule V C}
    (hP : P.IsWellFormed) (hx : IsFeasibleSchedule P x) : 0 ≤ makespan P x := by
  by_cases hne : Nonempty V
  · obtain ⟨v⟩ := hne
    have h0 := hx.start_nonneg v
    have hact := (P.actualTime_pos (hP.baseTime_pos v) (hx.compat_pos v)).le
    have hend : 0 ≤ x.endTime P v := by rw [Schedule.endTime_def]; linarith
    exact hend.trans (endTime_le_makespan P x v)
  · rw [makespan_def, dite_eq_right hne]

end ProblemAndSchedule

section TransitiveEdgeRedundancy

variable {V C : Type*} {r : ℕ}

/-- Problem instance obtained from `P` by removing the directed dependency arc `(u₀, v₀)`. -/
@[expose] def removeEdge (P : Problem V C r) (u₀ v₀ : V) : Problem V C r where
  dag := ⟨fun u v ↦ P.dag.Adj u v ∧ ¬ (u = u₀ ∧ v = v₀)⟩
  baseTime := P.baseTime
  demand := P.demand
  capacity := P.capacity
  compat := P.compat

lemma removeEdge_def (P : Problem V C r) (u₀ v₀ : V) :
    removeEdge P u₀ v₀ =
      { dag := ⟨fun u v ↦ P.dag.Adj u v ∧ ¬ (u = u₀ ∧ v = v₀)⟩
        baseTime := P.baseTime, demand := P.demand, capacity := P.capacity, compat := P.compat } :=
  rfl

@[simp, grind =] theorem removeEdge_dag_adj (P : Problem V C r) (u₀ v₀ u v : V) :
    (removeEdge P u₀ v₀).dag.Adj u v ↔ P.dag.Adj u v ∧ ¬ (u = u₀ ∧ v = v₀) := .rfl

@[simp, grind =] theorem removeEdge_baseTime (P : Problem V C r) (u₀ v₀ : V) :
    (removeEdge P u₀ v₀).baseTime = P.baseTime := rfl

@[simp, grind =] theorem removeEdge_demand (P : Problem V C r) (u₀ v₀ : V) :
    (removeEdge P u₀ v₀).demand = P.demand := rfl

@[simp, grind =] theorem removeEdge_capacity (P : Problem V C r) (u₀ v₀ : V) :
    (removeEdge P u₀ v₀).capacity = P.capacity := rfl

@[simp, grind =] theorem removeEdge_compat (P : Problem V C r) (u₀ v₀ : V) :
    (removeEdge P u₀ v₀).compat = P.compat := rfl

@[simp] theorem removeEdge_actualTime (P : Problem V C r) (u₀ v₀ v : V) (c : C) :
    (removeEdge P u₀ v₀).actualTime v c = P.actualTime v c := by
  simp [Problem.actualTime_def]

@[simp] theorem removeEdge_endTime (P : Problem V C r) (u₀ v₀ : V) (x : Schedule V C) (v : V) :
    Schedule.endTime (removeEdge P u₀ v₀) x v = Schedule.endTime P x v := by
  simp [Schedule.endTime_def]

@[simp] theorem removeEdge_runningTasks [Fintype V] [DecidableEq C] (P : Problem V C r)
    (u₀ v₀ : V) (x : Schedule V C) (τ : ℝ) (c : C) :
    runningTasks (removeEdge P u₀ v₀) x τ c = runningTasks P x τ c := by
  ext v; simp [mem_runningTasks]

@[simp] theorem removeEdge_makespan [Fintype V] (P : Problem V C r) (u₀ v₀ : V)
    (x : Schedule V C) : makespan (removeEdge P u₀ v₀) x = makespan P x := by
  have h : Schedule.endTime (removeEdge P u₀ v₀) x = Schedule.endTime P x :=
    funext (removeEdge_endTime P u₀ v₀ x)
  simp only [makespan_def, h]

/-- Removing a dependency edge preserves well-formedness of a scheduling instance. -/
theorem removeEdge_isWellFormed {P : Problem V C r} (hP : P.IsWellFormed) (u₀ v₀ : V) :
    (removeEdge P u₀ v₀).IsWellFormed :=
  ⟨hP.isAcyclic.anti (fun _ _ h ↦ h.1), hP.baseTime_pos, hP.demand_nonneg,
    hP.capacity_nonneg, hP.compat_nonneg⟩

private lemma transGen_removeEdge_le [Fintype V] [DecidableEq C] {P : Problem V C r}
    (hP : P.IsWellFormed) {u₀ v₀ : V} {x : Schedule V C}
    (hx : IsFeasibleSchedule (removeEdge P u₀ v₀) x) {u v : V}
    (hpath : Relation.TransGen (removeEdge P u₀ v₀).dag.Adj u v) :
    x.endTime P u ≤ x.start v := by
  induction hpath with
  | single h1 => exact (removeEdge_endTime P u₀ v₀ x u) ▸ hx.prec h1
  | @tail w z _ hwz ih =>
    have h2 := hx.prec hwz
    have hact := P.actualTime_pos (hP.baseTime_pos w) (hx.compat_pos w)
    rw [Schedule.endTime_def, removeEdge_actualTime] at h2
    rw [Schedule.endTime_def] at ih ⊢
    linarith

/-- Transitive-edge redundancy invariance: if an alternative positive-length directed path from `u₀`
to `v₀` exists in `removeEdge P u₀ v₀`, then deleting `(u₀, v₀)` preserves and reflects schedule
feasibility (`IsFeasibleSchedule`). -/
theorem removeEdge_isFeasibleSchedule_iff [Fintype V] [DecidableEq C] {P : Problem V C r}
    (hP : P.IsWellFormed) {u₀ v₀ : V}
    (hpath : Relation.TransGen (removeEdge P u₀ v₀).dag.Adj u₀ v₀) (x : Schedule V C) :
    IsFeasibleSchedule (removeEdge P u₀ v₀) x ↔ IsFeasibleSchedule P x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · refine ⟨fun u v hadj ↦ ?_, ?_, hx.compat_pos, hx.start_nonneg⟩
    · by_cases huv : u = u₀ ∧ v = v₀
      · rcases huv with ⟨rfl, rfl⟩; exact transGen_removeEdge_le hP hx hpath
      · rw [← removeEdge_endTime P u₀ v₀ x u]; exact hx.prec ⟨hadj, huv⟩
    · intro τ hτ c l
      simpa only [removeEdge_runningTasks, removeEdge_demand, removeEdge_capacity] using
        hx.cap hτ c l
  · refine ⟨fun u v hadj ↦ ?_, ?_, hx.compat_pos, hx.start_nonneg⟩
    · rw [removeEdge_endTime]; exact hx.prec hadj.1
    · intro τ hτ c l
      simpa only [removeEdge_runningTasks, removeEdge_demand, removeEdge_capacity] using
        hx.cap hτ c l

end TransitiveEdgeRedundancy

end Papers.arxiv_2603_23249
