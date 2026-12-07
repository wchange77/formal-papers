module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.OCO

import Mathlib.Tactic.NormNum

/-!
# Constructive List Scheduling

Formalization of constructive partial schedules, the list-scheduling generation map
$S_{\mathrm{list}} : \Omega_{\mathrm{action}} \to \mathcal{X}$, cross-pool swap invariance, and
quotient lifting onto schedule orders from Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and
Zaiwen Wen, *A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`); see
`Papers.arxiv_2603_23249.ListSchedulingGap` for the counterexample $\mathcal{P}_0$:

1. **Constructive scheduling state and eligibility**: `PartialSchedule`, `initPartialSchedule`,
   `PartialSchedule.toSchedule`, `partialActiveTasks`, `IsDispatchEligible`, `unscheduledTasks`,
   `readyTasks`, `poolAvailableCap`, `isDispatchEligible_iff_ready_and_cap`, `HasRunningTask`,
   `nextCompletionTime`, `dispatchStep`, `advanceStep`, `PartialSchedule.IsSound`.
2. **List scheduling map**: `listScheduleStep`, `listScheduleSteps`, `listSchedule`,
   `isFeasibleSchedule_listSchedule`, `listSchedule_congr_actionSeqRel`, `listScheduleOnOrder`.

## Main declarations

- `Papers.arxiv_2603_23249.PartialSchedule`, `Papers.arxiv_2603_23249.IsDispatchEligible`,
  `Papers.arxiv_2603_23249.unscheduledTasks`, `Papers.arxiv_2603_23249.readyTasks`,
  `Papers.arxiv_2603_23249.poolAvailableCap`,
  `Papers.arxiv_2603_23249.isDispatchEligible_iff_ready_and_cap`,
  `Papers.arxiv_2603_23249.HasRunningTask`, `Papers.arxiv_2603_23249.nextCompletionTime`,
  `Papers.arxiv_2603_23249.PartialSchedule.IsSound`
- `Papers.arxiv_2603_23249.listScheduleStep`, `Papers.arxiv_2603_23249.listScheduleSteps`,
  `Papers.arxiv_2603_23249.listSchedule`,
  `Papers.arxiv_2603_23249.isFeasibleSchedule_listSchedule`,
  `Papers.arxiv_2603_23249.listSchedule_congr_actionSeqRel`,
  `Papers.arxiv_2603_23249.listScheduleOnOrder`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 2.2 (lines 177–189), Section 2.3 (lines 200–214; list scheduling lines 205–210),
    Section 3.1 (lines 228–230), Section 3.2 (lines 324–325):
    `PartialSchedule`, `unscheduledTasks`, `readyTasks`, `poolAvailableCap`, `listSchedule`,
    `listSchedule_congr_actionSeqRel`, `listScheduleOnOrder`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section ConstructiveSchedulingState

variable {V C : Type*} {r : ℕ}

/-- Constructive partial schedule state maintaining the current simulation time `tCur`, the set
of dispatched tasks `done`, start times `start`, and pool assignments `pool`. -/
@[ext] structure PartialSchedule (V C : Type*) where
  /-- Current simulation time. -/
  tCur : ℝ
  /-- Set of tasks dispatched so far. -/
  done : Finset V
  /-- Start time assigned to each task. -/
  start : V → ℝ
  /-- Resource pool assigned to each task. -/
  pool : V → C

/-- Initial constructive partial schedule at time `0` with no dispatched tasks. -/
@[expose] def initPartialSchedule (defaultPool : C) : PartialSchedule V C :=
  ⟨0, ∅, fun _ ↦ 0, fun _ ↦ defaultPool⟩

lemma initPartialSchedule_def (defaultPool : C) :
    initPartialSchedule (V := V) defaultPool = ⟨0, ∅, fun _ ↦ 0, fun _ ↦ defaultPool⟩ := rfl

@[simp, grind =] theorem initPartialSchedule_tCur (defaultPool : C) :
    (initPartialSchedule (V := V) defaultPool).tCur = 0 := rfl

@[simp, grind =] theorem initPartialSchedule_done (defaultPool : C) :
    (initPartialSchedule (V := V) defaultPool).done = ∅ := rfl

@[simp, grind =] theorem initPartialSchedule_start (defaultPool : C) :
    (initPartialSchedule (V := V) defaultPool).start = fun _ ↦ 0 := rfl

@[simp, grind =] theorem initPartialSchedule_pool (defaultPool : C) :
    (initPartialSchedule (V := V) defaultPool).pool = fun _ ↦ defaultPool := rfl

/-- Project a `PartialSchedule` to a `Schedule`. -/
@[expose] def PartialSchedule.toSchedule (st : PartialSchedule V C) : Schedule V C :=
  ⟨st.start, st.pool⟩

lemma PartialSchedule.toSchedule_def (st : PartialSchedule V C) :
    st.toSchedule = ⟨st.start, st.pool⟩ := rfl

@[simp, grind =] theorem PartialSchedule.toSchedule_start (st : PartialSchedule V C) :
    st.toSchedule.start = st.start := rfl

@[simp, grind =] theorem PartialSchedule.toSchedule_pool (st : PartialSchedule V C) :
    st.toSchedule.pool = st.pool := rfl

/-- Dispatched tasks actively running on pool `c` at time `τ` in partial schedule `st`. -/
@[expose] noncomputable def partialActiveTasks [DecidableEq C] (P : Problem V C r)
    (st : PartialSchedule V C) (τ : ℝ) (c : C) : Finset V :=
  @Finset.filter V
    (fun u ↦ st.pool u = c ∧ st.start u ≤ τ ∧ τ < st.start u + P.actualTime u (st.pool u))
    (fun u ↦ @instDecidableAnd _ _ (decEq (st.pool u) c)
      (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))
    st.done

lemma partialActiveTasks_def [DecidableEq C] (P : Problem V C r)
    (st : PartialSchedule V C) (τ : ℝ) (c : C) :
    partialActiveTasks P st τ c =
      @Finset.filter V
        (fun u ↦ st.pool u = c ∧ st.start u ≤ τ ∧ τ < st.start u + P.actualTime u (st.pool u))
        (fun u ↦ @instDecidableAnd _ _ (decEq (st.pool u) c)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))
        st.done := rfl

@[simp, grind =] theorem mem_partialActiveTasks [DecidableEq C] (P : Problem V C r)
    (st : PartialSchedule V C) (τ : ℝ) (c : C) (u : V) :
    u ∈ partialActiveTasks P st τ c ↔
      u ∈ st.done ∧ st.pool u = c ∧ st.start u ≤ τ ∧
        τ < st.start u + P.actualTime u (st.pool u) := by
  simp [partialActiveTasks_def]

theorem partialActiveTasks_eq_runningTasks [Fintype V] [DecidableEq C] (P : Problem V C r)
    {st : PartialSchedule V C} (hd : st.done = Finset.univ) (τ : ℝ) (c : C) :
    partialActiveTasks P st τ c = runningTasks P st.toSchedule τ c := by
  ext u
  simp [mem_partialActiveTasks, mem_runningTasks, hd, Schedule.endTime_def]

/-- Action `(v, c)` is eligible for dispatch in partial schedule `st` at current time `st.tCur`.
-/
@[expose] def IsDispatchEligible [DecidableEq C] (P : Problem V C r) (st : PartialSchedule V C)
    (v : V) (c : C) : Prop :=
  v ∉ st.done ∧
    (∀ u : V, P.dag.Adj u v → u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur) ∧
    (∀ l : Fin r, P.demand v l + ∑ u ∈ partialActiveTasks P st st.tCur c, P.demand u l ≤
      P.capacity c l) ∧
    0 < P.compat v c

lemma isDispatchEligible_def [DecidableEq C] (P : Problem V C r) (st : PartialSchedule V C)
    (v : V) (c : C) :
    IsDispatchEligible P st v c =
      (v ∉ st.done ∧
        (∀ u : V, P.dag.Adj u v →
          u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur) ∧
        (∀ l : Fin r, P.demand v l + ∑ u ∈ partialActiveTasks P st st.tCur c, P.demand u l ≤
          P.capacity c l) ∧
        0 < P.compat v c) := rfl

@[simp, grind =] theorem isDispatchEligible_iff [DecidableEq C] {P : Problem V C r}
    {st : PartialSchedule V C} {v : V} {c : C} :
    IsDispatchEligible P st v c ↔
      v ∉ st.done ∧
        (∀ u : V, P.dag.Adj u v →
          u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur) ∧
        (∀ l : Fin r, P.demand v l + ∑ u ∈ partialActiveTasks P st st.tCur c, P.demand u l ≤
          P.capacity c l) ∧
        0 < P.compat v c := .rfl

/-- Set of tasks not yet dispatched in partial schedule `st`. -/
@[expose] def unscheduledTasks [Fintype V] [DecidableEq V] (st : PartialSchedule V C) : Finset V :=
  Finset.univ \ st.done

lemma unscheduledTasks_def [Fintype V] [DecidableEq V] (st : PartialSchedule V C) :
    unscheduledTasks st = Finset.univ \ st.done := rfl

@[simp, grind =] theorem mem_unscheduledTasks [Fintype V] [DecidableEq V]
    {st : PartialSchedule V C} {v : V} :
    v ∈ unscheduledTasks st ↔ v ∉ st.done := by
  simp [unscheduledTasks_def]

@[simp, grind =] theorem unscheduledTasks_eq_empty_iff [Fintype V] [DecidableEq V]
    {st : PartialSchedule V C} :
    unscheduledTasks st = ∅ ↔ st.done = Finset.univ := by
  rw [unscheduledTasks_def, sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]

/-- Set of unscheduled tasks whose predecessors in `P.dag` have all completed by `st.tCur`. -/
@[expose] noncomputable def readyTasks [Fintype V] [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) : Finset V :=
  @Finset.filter V
    (fun v ↦ ∀ u : V, P.dag.Adj u v →
      u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur)
    (Classical.decPred _) (unscheduledTasks st)

lemma readyTasks_def [Fintype V] [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) :
    readyTasks P st =
      @Finset.filter V
        (fun v ↦ ∀ u : V, P.dag.Adj u v →
          u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur)
        (Classical.decPred _) (unscheduledTasks st) := rfl

@[simp, grind =] theorem mem_readyTasks [Fintype V] [DecidableEq V] {P : Problem V C r}
    {st : PartialSchedule V C} {v : V} :
    v ∈ readyTasks P st ↔
      v ∉ st.done ∧
        ∀ u : V, P.dag.Adj u v →
          u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur := by
  simp only [readyTasks_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_unscheduledTasks]

theorem readyTasks_subset_unscheduledTasks [Fintype V] [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) :
    readyTasks P st ⊆ unscheduledTasks st :=
  @Finset.filter_subset _ _ (Classical.decPred _) _

/-- Available capacity of resource `l` on pool `c` at current time `st.tCur`. -/
@[expose] noncomputable def poolAvailableCap [DecidableEq C] (P : Problem V C r)
    (st : PartialSchedule V C) (c : C) (l : Fin r) : ℝ :=
  P.capacity c l - ∑ u ∈ partialActiveTasks P st st.tCur c, P.demand u l

lemma poolAvailableCap_def [DecidableEq C] (P : Problem V C r)
    (st : PartialSchedule V C) (c : C) (l : Fin r) :
    poolAvailableCap P st c l =
      P.capacity c l - ∑ u ∈ partialActiveTasks P st st.tCur c, P.demand u l := rfl

/-- Action `(v, c)` is eligible for dispatch iff `v` is ready, pool `c` has sufficient
available capacity across all resources, and `(v, c)` is compatible. -/
theorem isDispatchEligible_iff_ready_and_cap [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {st : PartialSchedule V C} {v : V} {c : C} :
    IsDispatchEligible P st v c ↔
      v ∈ readyTasks P st ∧ (∀ l : Fin r, P.demand v l ≤ poolAvailableCap P st c l) ∧
        0 < P.compat v c := by
  simp only [isDispatchEligible_iff, mem_readyTasks, poolAvailableCap_def, le_sub_iff_add_le,
    and_assoc]

/-- Predicate asserting that some dispatched task in `st` is actively running at `st.tCur`. -/
@[expose] def HasRunningTask (P : Problem V C r) (st : PartialSchedule V C) : Prop :=
  ∃ u ∈ st.done, st.start u ≤ st.tCur ∧ st.tCur < st.start u + P.actualTime u (st.pool u)

lemma hasRunningTask_def (P : Problem V C r) (st : PartialSchedule V C) :
    HasRunningTask P st =
      (∃ u ∈ st.done, st.start u ≤ st.tCur ∧ st.tCur < st.start u + P.actualTime u (st.pool u)) :=
  rfl

@[simp, grind =] theorem hasRunningTask_iff {P : Problem V C r} {st : PartialSchedule V C} :
    HasRunningTask P st ↔
      ∃ u ∈ st.done, st.start u ≤ st.tCur ∧ st.tCur < st.start u + P.actualTime u (st.pool u) :=
  .rfl

/-- Finset of dispatched tasks actively running at `st.tCur`. -/
@[expose] noncomputable def runningSet (P : Problem V C r) (st : PartialSchedule V C) :
    Finset V :=
  @Finset.filter V
    (fun u ↦ st.start u ≤ st.tCur ∧ st.tCur < st.start u + P.actualTime u (st.pool u))
    (Classical.decPred _) st.done

lemma mem_runningSet {P : Problem V C r} {st : PartialSchedule V C} {u : V} :
    u ∈ runningSet P st ↔
      u ∈ st.done ∧ st.start u ≤ st.tCur ∧ st.tCur < st.start u + P.actualTime u (st.pool u) := by
  simp only [runningSet, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Next completion time among dispatched tasks currently running at `st.tCur` (or `st.tCur` if
no task is running). -/
@[expose] noncomputable def nextCompletionTime (P : Problem V C r) (st : PartialSchedule V C) :
    ℝ :=
  if h : (runningSet P st).Nonempty then
    ((runningSet P st).image fun u ↦ st.start u + P.actualTime u (st.pool u)).min'
      (Finset.image_nonempty.mpr h)
  else st.tCur

lemma nextCompletionTime_def (P : Problem V C r) (st : PartialSchedule V C) :
    nextCompletionTime P st =
      if h : (runningSet P st).Nonempty then
        ((runningSet P st).image fun u ↦ st.start u + P.actualTime u (st.pool u)).min'
          (Finset.image_nonempty.mpr h)
      else st.tCur := rfl

theorem hasRunningTask_iff_runningSet_nonempty {P : Problem V C r} {st : PartialSchedule V C} :
    HasRunningTask P st ↔ (runningSet P st).Nonempty := by
  simp only [hasRunningTask_iff, Finset.Nonempty, mem_runningSet]

theorem tCur_lt_nextCompletionTime {P : Problem V C r} {st : PartialSchedule V C}
    (hrun : HasRunningTask P st) : st.tCur < nextCompletionTime P st := by
  have hne := hasRunningTask_iff_runningSet_nonempty.mp hrun
  rw [nextCompletionTime_def, dite_eq_left hne]
  let S := (runningSet P st).image fun u ↦ st.start u + P.actualTime u (st.pool u)
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S (Finset.image_nonempty.mpr hne))
  rw [← heq]
  exact (mem_runningSet.mp hu).2.2

theorem tCur_le_nextCompletionTime (P : Problem V C r) (st : PartialSchedule V C) :
    st.tCur ≤ nextCompletionTime P st := by
  by_cases hrun : HasRunningTask P st
  · exact (tCur_lt_nextCompletionTime hrun).le
  · rw [nextCompletionTime_def,
      dite_eq_right_iff.mpr fun h ↦ (hrun (hasRunningTask_iff_runningSet_nonempty.mpr h)).elim]

theorem nextCompletionTime_le_endTime {P : Problem V C r} {st : PartialSchedule V C} {u : V}
    (hu : u ∈ st.done) (h1 : st.start u ≤ st.tCur)
    (h2 : st.tCur < st.start u + P.actualTime u (st.pool u)) :
    nextCompletionTime P st ≤ st.start u + P.actualTime u (st.pool u) := by
  have hur : u ∈ runningSet P st := mem_runningSet.mpr ⟨hu, h1, h2⟩
  have hne : (runningSet P st).Nonempty := ⟨u, hur⟩
  rw [nextCompletionTime_def, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hur)

theorem exists_running_endTime_eq_nextCompletionTime {P : Problem V C r}
    {st : PartialSchedule V C} (hrun : HasRunningTask P st) :
    ∃ u ∈ st.done, st.start u ≤ st.tCur ∧ st.tCur < st.start u + P.actualTime u (st.pool u) ∧
      st.start u + P.actualTime u (st.pool u) = nextCompletionTime P st := by
  classical
  have hne := hasRunningTask_iff_runningSet_nonempty.mp hrun
  let S := (runningSet P st).image fun u ↦ st.start u + P.actualTime u (st.pool u)
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S (Finset.image_nonempty.mpr hne))
  obtain ⟨hud, h1, h2⟩ := mem_runningSet.mp hu
  refine ⟨u, hud, h1, h2, ?_⟩
  rw [nextCompletionTime_def, dite_eq_left hne, heq]

/-- Dispatch task `v` onto pool `c` at current time `st.tCur`. -/
@[expose] def dispatchStep [DecidableEq V] (st : PartialSchedule V C) (v : V) (c : C) :
    PartialSchedule V C :=
  ⟨st.tCur, insert v st.done, fun u ↦ if u = v then st.tCur else st.start u,
    fun u ↦ if u = v then c else st.pool u⟩

lemma dispatchStep_def [DecidableEq V] (st : PartialSchedule V C) (v : V) (c : C) :
    dispatchStep st v c =
      ⟨st.tCur, insert v st.done, fun u ↦ if u = v then st.tCur else st.start u,
        fun u ↦ if u = v then c else st.pool u⟩ := rfl

@[simp, grind =] theorem dispatchStep_tCur [DecidableEq V] (st : PartialSchedule V C) (v : V)
    (c : C) : (dispatchStep st v c).tCur = st.tCur := rfl

@[simp, grind =] theorem dispatchStep_done [DecidableEq V] (st : PartialSchedule V C) (v : V)
    (c : C) : (dispatchStep st v c).done = insert v st.done := rfl

@[simp, grind =] theorem dispatchStep_start [DecidableEq V] (st : PartialSchedule V C) (v : V)
    (c : C) (u : V) :
    (dispatchStep st v c).start u = if u = v then st.tCur else st.start u := rfl

@[simp, grind =] theorem dispatchStep_pool [DecidableEq V] (st : PartialSchedule V C) (v : V)
    (c : C) (u : V) :
    (dispatchStep st v c).pool u = if u = v then c else st.pool u := rfl

/-- Advance simulation time to `nextCompletionTime P st` without modifying dispatched tasks. -/
@[expose] noncomputable def advanceStep (P : Problem V C r) (st : PartialSchedule V C) :
    PartialSchedule V C :=
  ⟨nextCompletionTime P st, st.done, st.start, st.pool⟩

lemma advanceStep_def (P : Problem V C r) (st : PartialSchedule V C) :
    advanceStep P st = ⟨nextCompletionTime P st, st.done, st.start, st.pool⟩ := rfl

@[simp, grind =] theorem advanceStep_tCur (P : Problem V C r) (st : PartialSchedule V C) :
    (advanceStep P st).tCur = nextCompletionTime P st := rfl

@[simp, grind =] theorem advanceStep_done (P : Problem V C r) (st : PartialSchedule V C) :
    (advanceStep P st).done = st.done := rfl

@[simp, grind =] theorem advanceStep_start (P : Problem V C r) (st : PartialSchedule V C) :
    (advanceStep P st).start = st.start := rfl

@[simp, grind =] theorem advanceStep_pool (P : Problem V C r) (st : PartialSchedule V C) :
    (advanceStep P st).pool = st.pool := rfl

/-- Soundness invariant maintained across constructive dispatch and time-advance steps. -/
@[expose] def PartialSchedule.IsSound [DecidableEq C] (P : Problem V C r)
    (st : PartialSchedule V C) : Prop :=
  0 ≤ st.tCur ∧
    (∀ u ∈ st.done, 0 ≤ st.start u ∧ st.start u ≤ st.tCur ∧ 0 < P.compat u (st.pool u)) ∧
    (∀ u v : V, P.dag.Adj u v → v ∈ st.done →
      u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.start v) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
      ∑ u ∈ partialActiveTasks P st τ c, P.demand u l ≤ P.capacity c l)

lemma PartialSchedule.isSound_def [DecidableEq C] (P : Problem V C r) (st : PartialSchedule V C) :
    st.IsSound P =
      (0 ≤ st.tCur ∧
        (∀ u ∈ st.done, 0 ≤ st.start u ∧ st.start u ≤ st.tCur ∧ 0 < P.compat u (st.pool u)) ∧
        (∀ u v : V, P.dag.Adj u v → v ∈ st.done →
          u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.start v) ∧
        (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
          ∑ u ∈ partialActiveTasks P st τ c, P.demand u l ≤ P.capacity c l)) := rfl

@[simp, grind =] theorem PartialSchedule.isSound_iff [DecidableEq C] {P : Problem V C r}
    {st : PartialSchedule V C} :
    st.IsSound P ↔
      0 ≤ st.tCur ∧
        (∀ u ∈ st.done, 0 ≤ st.start u ∧ st.start u ≤ st.tCur ∧ 0 < P.compat u (st.pool u)) ∧
        (∀ u v : V, P.dag.Adj u v → v ∈ st.done →
          u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.start v) ∧
        (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
          ∑ u ∈ partialActiveTasks P st τ c, P.demand u l ≤ P.capacity c l) := .rfl

theorem isSound_initPartialSchedule [DecidableEq C] {P : Problem V C r} (hP : P.IsWellFormed)
    (defaultPool : C) : (initPartialSchedule (V := V) defaultPool).IsSound P := by
  refine ⟨le_rfl, fun _ hu ↦ by simp at hu, fun _ _ _ hv ↦ by simp at hv,
    fun τ _ c l ↦ ?_⟩
  have hemp : partialActiveTasks P (initPartialSchedule defaultPool) τ c = ∅ := by
    ext u; simp
  rw [hemp, Finset.sum_empty]
  exact hP.capacity_nonneg c l

theorem PartialSchedule.IsSound.dispatchStep [DecidableEq V] [DecidableEq C] {P : Problem V C r}
    {st : PartialSchedule V C} (hP : P.IsWellFormed) (hs : st.IsSound P) {v : V} {c : C}
    (helig : IsDispatchEligible P st v c) :
    (Papers.arxiv_2603_23249.dispatchStep st v c).IsSound P := by
  rcases hs with ⟨ht0, hdone, hprec, hcap⟩
  rcases helig with ⟨hv_not, hv_prec, hv_cap, hv_compat⟩
  refine ⟨ht0, fun u hu ↦ ?_, fun u' v' hadj hv' ↦ ?_, fun τ hτ c' l ↦ ?_⟩
  · rcases Finset.mem_insert.mp hu with rfl | hu'
    · simpa [ht0] using hv_compat
    · have hne : u ≠ v := fun h ↦ hv_not (h ▸ hu')
      simpa [hne] using hdone u hu'
  · rcases Finset.mem_insert.mp hv' with rfl | hv''
    · obtain ⟨hu_done, hu_end⟩ := hv_prec u' hadj
      have hne : u' ≠ v' := fun h ↦ hv_not (h ▸ hu_done)
      refine ⟨Finset.mem_insert_of_mem hu_done, ?_⟩
      simpa [hne] using hu_end
    · have hvne : v' ≠ v := fun h ↦ hv_not (h ▸ hv'')
      obtain ⟨hu_done, hu_end⟩ := hprec u' v' hadj hv''
      have hune : u' ≠ v := fun h ↦ hv_not (h ▸ hu_done)
      refine ⟨Finset.mem_insert_of_mem hu_done, ?_⟩
      simpa [hune, hvne] using hu_end
  · by_cases hv_act :
        v ∈ partialActiveTasks P (Papers.arxiv_2603_23249.dispatchStep st v c) τ c'
    · rw [mem_partialActiveTasks] at hv_act
      rcases hv_act with ⟨_, hcc', hτ1, hτ2⟩
      simp only [dispatchStep_pool, ↓reduceIte, dispatchStep_start] at hcc' hτ1 hτ2
      subst hcc'
      have hsub :
          partialActiveTasks P (Papers.arxiv_2603_23249.dispatchStep st v c) τ c ⊆
            insert v (partialActiveTasks P st st.tCur c) := by
        intro u hu
        rw [mem_partialActiveTasks] at hu
        rcases Finset.mem_insert.mp hu.1 with rfl | hu_old
        · exact Finset.mem_insert_self _ _
        · have hne : u ≠ v := fun h ↦ hv_not (h ▸ hu_old)
          apply Finset.mem_insert_of_mem
          rw [mem_partialActiveTasks]
          have hst_le := (hdone u hu_old).2.1
          simp only [dispatchStep_pool, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
            dispatchStep_start] at hu
          exact ⟨hu_old, hu.2.1, hst_le, lt_of_le_of_lt hτ1 hu.2.2.2⟩
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hP.demand_nonneg z l
      have hv_not_old : v ∉ partialActiveTasks P st st.tCur c :=
        fun h ↦ hv_not (mem_partialActiveTasks P st st.tCur c v |>.mp h).1
      rw [Finset.sum_insert hv_not_old] at hsum
      exact hsum.trans (hv_cap l)
    · have hsub :
          partialActiveTasks P (Papers.arxiv_2603_23249.dispatchStep st v c) τ c' ⊆
            partialActiveTasks P st τ c' := by
        intro u hu
        have hne : u ≠ v := fun h ↦ hv_act (h ▸ hu)
        rw [mem_partialActiveTasks] at hu ⊢
        rcases Finset.mem_insert.mp hu.1 with rfl | hu_old
        · exact (hne rfl).elim
        · have hu' : st.pool u = c' ∧ st.start u ≤ τ ∧
              τ < st.start u + P.actualTime u (st.pool u) := by
            simpa [hne] using hu.2
          exact ⟨hu_old, hu'⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun z _ _ ↦ hP.demand_nonneg z l).trans (hcap τ hτ c' l)

theorem PartialSchedule.IsSound.advanceStep [DecidableEq C] {P : Problem V C r}
    {st : PartialSchedule V C} (hs : st.IsSound P) :
    (Papers.arxiv_2603_23249.advanceStep P st).IsSound P := by
  rcases hs with ⟨ht0, hdone, hprec, hcap⟩
  have hle := tCur_le_nextCompletionTime P st
  refine ⟨ht0.trans hle, fun u hu ↦ ?_, fun u v hadj hv ↦ ?_, fun τ hτ c l ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hdone u hu
    exact ⟨h1, h2.trans hle, h3⟩
  · exact hprec u v hadj hv
  · have heq : partialActiveTasks P (Papers.arxiv_2603_23249.advanceStep P st) τ c =
        partialActiveTasks P st τ c := by
      ext u; simp [mem_partialActiveTasks]
    rw [heq]
    exact hcap τ hτ c l

theorem PartialSchedule.IsSound.isFeasibleSchedule [Fintype V] [DecidableEq C] {P : Problem V C r}
    {st : PartialSchedule V C} (hs : st.IsSound P) (hd : st.done = Finset.univ) :
    IsFeasibleSchedule P st.toSchedule := by
  rcases hs with ⟨_, hdone, hprec, hcap⟩
  refine ⟨fun u v hadj ↦ ?_, fun τ hτ c l ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [Schedule.endTime_def, PartialSchedule.toSchedule_start, PartialSchedule.toSchedule_pool]
    exact (hprec u v hadj (hd ▸ Finset.mem_univ v)).2
  · rw [← partialActiveTasks_eq_runningTasks P hd]
    exact hcap τ hτ c l
  · exact (hdone v (hd ▸ Finset.mem_univ v)).2.2
  · exact (hdone v (hd ▸ Finset.mem_univ v)).1

private noncomputable def completedTasks (P : Problem V C r) (st : PartialSchedule V C) :
    Finset V :=
  @Finset.filter V (fun u ↦ st.start u + P.actualTime u (st.pool u) ≤ st.tCur)
    (Classical.decPred _) st.done

private lemma mem_completedTasks {P : Problem V C r} {st : PartialSchedule V C} {u : V} :
    u ∈ completedTasks P st ↔
      u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur := by
  simp only [completedTasks, @Finset.mem_filter _ _ (Classical.decPred _)]

private lemma completedTasks_card_dispatchStep [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) {v : V} {c : C} (hv : v ∉ st.done) :
    (completedTasks P st).card ≤ (completedTasks P (dispatchStep st v c)).card := by
  refine Finset.card_le_card fun u hu ↦ ?_
  obtain ⟨hud, hend⟩ := mem_completedTasks.mp hu
  have hne : u ≠ v := fun h ↦ hv (h ▸ hud)
  exact mem_completedTasks.mpr ⟨Finset.mem_insert_of_mem hud, by simpa [hne] using hend⟩

private lemma completedTasks_card_lt_advanceStep (P : Problem V C r) (st : PartialSchedule V C)
    (hrun : HasRunningTask P st) :
    (completedTasks P st).card < (completedTasks P (advanceStep P st)).card := by
  obtain ⟨w, hw_done, hw_le, hw_lt, hw_eq⟩ := exists_running_endTime_eq_nextCompletionTime hrun
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨w, ?_, ?_⟩)
  · intro u hu
    obtain ⟨hud, hend⟩ := mem_completedTasks.mp hu
    exact mem_completedTasks.mpr ⟨hud, hend.trans (tCur_le_nextCompletionTime P st)⟩
  · exact mem_completedTasks.mpr ⟨hw_done, by simp [hw_eq]⟩
  · intro hmem
    have := (mem_completedTasks.mp hmem).2
    linarith

theorem exists_isDispatchEligible_of_not_hasRunningTask [Fintype V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    {st : PartialSchedule V C} (hs : st.IsSound P) (hnot : ¬ HasRunningTask P st)
    (hne : st.done ≠ Finset.univ) :
    ∃ v c, IsDispatchEligible P st v c := by
  classical
  have hrem_ne : (Finset.univ \ st.done).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (Finset.eq_univ_iff_forall.mpr fun v ↦
      by_contra fun hv ↦
        Finset.notMem_empty v (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hP.isAcyclic
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image (Finset.univ \ st.done) (fun z ↦ (σ z).1)
    hrem_ne
  have hv_not : v ∉ st.done := (Finset.mem_sdiff.mp hv_mem).2
  obtain ⟨c, hc⟩ := hcompat v
  refine ⟨v, c, hv_not, fun u hadj ↦ ?_, fun l ↦ ?_, hc.2⟩
  · have hu_done : u ∈ st.done := by
      by_contra hu_not
      have hle := hv_min u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩)
      have hlt : (σ u).1 < (σ v).1 := Fin.lt_def.mp (hσ hadj)
      omega
    refine ⟨hu_done, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hnot ⟨u, hu_done, (hs.2.1 u hu_done).2.1, hlt⟩
  · have hemp : partialActiveTasks P st st.tCur c = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨hud, _, h1, h2⟩ := (mem_partialActiveTasks P st st.tCur c u).mp hu
      exact hnot ⟨u, hud, h1, h2⟩
    rw [hemp, Finset.sum_empty, add_zero]
    exact hc.1 l

end ConstructiveSchedulingState

section ListScheduling

variable {V C : Type*} {r : ℕ}

/-- Single step of constructive list scheduling along priority list `ω`. -/
@[expose] noncomputable def listScheduleStep [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) (st : PartialSchedule V C) : PartialSchedule V C :=
  if st.done = Finset.univ then st
  else
    match ω.find? (fun a ↦ @decide (IsDispatchEligible P st a.1 a.2) (Classical.propDecidable _))
    with
    | some (v, c) => dispatchStep st v c
    | none =>
      if @decide (HasRunningTask P st) (Classical.propDecidable _) then advanceStep P st
      else st

/-- Definitional unfolding of `listScheduleStep`. -/
lemma listScheduleStep_def [Fintype V] [DecidableEq V] [DecidableEq C] (P : Problem V C r)
    (ω : List (V × C)) (st : PartialSchedule V C) :
    listScheduleStep P ω st =
      if st.done = Finset.univ then st
      else
        match ω.find?
          (fun a ↦ @decide (IsDispatchEligible P st a.1 a.2) (Classical.propDecidable _)) with
        | some (v, c) => dispatchStep st v c
        | none =>
          if @decide (HasRunningTask P st) (Classical.propDecidable _) then advanceStep P st
          else st := rfl

/-- Iterate `listScheduleStep` `k` times from partial schedule `st`. -/
@[expose] noncomputable def listScheduleSteps [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) : ℕ → PartialSchedule V C → PartialSchedule V C
  | 0, st => st
  | k + 1, st => listScheduleSteps P ω k (listScheduleStep P ω st)

/-- Base case unfolding of `listScheduleSteps`. -/
@[simp] theorem listScheduleSteps_zero [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) (st : PartialSchedule V C) :
    listScheduleSteps P ω 0 st = st := rfl

/-- Step unfolding of `listScheduleSteps`. -/
@[simp] theorem listScheduleSteps_succ [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) (k : ℕ) (st : PartialSchedule V C) :
    listScheduleSteps P ω (k + 1) st =
      listScheduleSteps P ω k (listScheduleStep P ω st) := rfl

/-- List scheduling generation map $S_{\mathrm{list}} : \Omega_{\mathrm{action}} \to \mathcal{X}$.
Starting at time `0`, repeatedly dispatches the earliest eligible action in `ω`, or advances to
the next task completion event when no action in `ω` is eligible, terminating within
`2 * Fintype.card V` steps. -/
@[expose] noncomputable def listSchedule [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty C]
    (P : Problem V C r) (ω : List (V × C)) : Schedule V C :=
  (listScheduleSteps P ω (2 * Fintype.card V)
    (initPartialSchedule (Classical.arbitrary C))).toSchedule

lemma listSchedule_def [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty C]
    (P : Problem V C r) (ω : List (V × C)) :
    listSchedule P ω =
      (listScheduleSteps P ω (2 * Fintype.card V)
        (initPartialSchedule (Classical.arbitrary C))).toSchedule := rfl

private lemma listScheduleSteps_add [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) (a b : ℕ) (st : PartialSchedule V C) :
    listScheduleSteps P ω (a + b) st = listScheduleSteps P ω b (listScheduleSteps P ω a st) := by
  induction a generalizing st with
  | zero => simp [listScheduleSteps]
  | succ a ih =>
    rw [Nat.succ_add, listScheduleSteps, listScheduleSteps, ih]

private noncomputable def schedulePotential [Fintype V] (P : Problem V C r)
    (st : PartialSchedule V C) : ℕ :=
  (Fintype.card V - st.done.card) + (Fintype.card V - (completedTasks P st).card)

private lemma schedulePotential_eq_zero_iff [Fintype V] {P : Problem V C r}
    {st : PartialSchedule V C} :
    schedulePotential P st = 0 → st.done = Finset.univ := by
  intro h
  have h1 : Fintype.card V ≤ st.done.card := by
    have : Fintype.card V - st.done.card = 0 := by
      dsimp only [schedulePotential] at h; omega
    omega
  exact Finset.eq_univ_of_card st.done (le_antisymm (Finset.card_le_univ st.done) h1)

private lemma listScheduleSteps_of_done_univ [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) (k : ℕ) {st : PartialSchedule V C}
    (hd : st.done = Finset.univ) : listScheduleSteps P ω k st = st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [listScheduleSteps, listScheduleStep, ite_eq_left_iff.mpr fun h ↦ (h hd).elim, ih]

private lemma listScheduleSteps_sound_done [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) {ω : List (V × C)} (hω : IsActionSeq P ω) :
    ∀ (k : ℕ) (st : PartialSchedule V C),
      st.IsSound P → schedulePotential P st ≤ k →
      (listScheduleSteps P ω k st).IsSound P ∧ (listScheduleSteps P ω k st).done = Finset.univ := by
  intro k
  induction k with
  | zero =>
    intro st hs hpot
    have hd := schedulePotential_eq_zero_iff (Nat.le_zero.mp hpot)
    exact ⟨hs, hd⟩
  | succ k ih =>
    intro st hs hpot
    by_cases hd : st.done = Finset.univ
    · rw [listScheduleSteps_of_done_univ P ω (k + 1) hd]
      exact ⟨hs, hd⟩
    · have hstep : (listScheduleStep P ω st).IsSound P ∧
          schedulePotential P (listScheduleStep P ω st) ≤ k := by
        rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
        split
        · rename_i v c hfind
          have hmem := List.mem_of_find?_eq_some hfind
          have helig : IsDispatchEligible P st v c :=
            @of_decide_eq_true _ (Classical.propDecidable _) (by
              have h := List.find?_some hfind; exact h)
          have hcard : (dispatchStep st v c).done.card = st.done.card + 1 :=
            Finset.card_insert_of_notMem helig.1
          have hle1 : st.done.card < Fintype.card V := by
            by_contra hnot
            exact hd (Finset.eq_univ_of_card st.done
              (le_antisymm (Finset.card_le_univ st.done) (not_lt.mp hnot)))
          have hcomp_le := completedTasks_card_dispatchStep (c := c) P st helig.1
          refine ⟨hs.dispatchStep hP helig, ?_⟩
          dsimp only [schedulePotential] at hpot ⊢
          rw [hcard]
          omega
        · rename_i hfind
          by_cases hrun : HasRunningTask P st
          · rw [ite_eq_left_iff.mpr fun h ↦ (h (@decide_eq_true _ (Classical.propDecidable _)
              hrun)).elim]
            have hlt := completedTasks_card_lt_advanceStep P st hrun
            have hle2 : (completedTasks P (advanceStep P st)).card ≤ Fintype.card V :=
              Finset.card_le_univ _
            refine ⟨hs.advanceStep, ?_⟩
            dsimp only [schedulePotential] at hpot ⊢
            rw [advanceStep_done]
            omega
          · exfalso
            obtain ⟨v, c', helig⟩ := exists_isDispatchEligible_of_not_hasRunningTask hP
              (fun v ↦ let ⟨c, hc⟩ := hω.exists_mem_of_vertex v; ⟨c, hω.compatible hc⟩)
              hs hrun hd
            obtain ⟨c, hvc⟩ := hω.exists_mem_of_vertex v
            have helig_c : IsDispatchEligible P st v c := by
              refine ⟨helig.1, helig.2.1, fun l ↦ ?_, (hω.compatible hvc).2⟩
              have hemp : partialActiveTasks P st st.tCur c = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro u hu
                obtain ⟨hud, _, h1, h2⟩ := (mem_partialActiveTasks P st st.tCur c u).mp hu
                exact hrun ⟨u, hud, h1, h2⟩
              rw [hemp, Finset.sum_empty, add_zero]
              exact (hω.compatible hvc).1 l
            exact absurd (@decide_eq_true _ (Classical.propDecidable _) helig_c)
              (List.find?_eq_none.mp hfind (v, c) hvc)
      exact ih (listScheduleStep P ω st) hstep.1 hstep.2

/-- For every well-formed instance `P` and valid action sequence `ω`, `listSchedule P ω` is a
feasible schedule (`IsFeasibleSchedule P`). -/
theorem isFeasibleSchedule_listSchedule [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty C]
    {P : Problem V C r} (hP : P.IsWellFormed) {ω : List (V × C)} (hω : IsActionSeq P ω) :
    IsFeasibleSchedule P (listSchedule P ω) := by
  rw [listSchedule_def]
  have hpot : schedulePotential P (initPartialSchedule (V := V) (Classical.arbitrary C)) ≤
      2 * Fintype.card V := by
    dsimp only [schedulePotential]
    omega
  obtain ⟨hs, hd⟩ := listScheduleSteps_sound_done hP hω (2 * Fintype.card V)
    (initPartialSchedule (Classical.arbitrary C))
    (isSound_initPartialSchedule hP (Classical.arbitrary C)) hpot
  exact hs.isFeasibleSchedule hd

private lemma find?_append_eq_none_left {α : Type*} (p : α → Bool) {l₁ l₂ : List α} :
    (l₁ ++ l₂).find? p = none ↔ l₁.find? p = none ∧ l₂.find? p = none := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p a <;> simp

private lemma not_eligible_dispatchStep_of_not_eligible [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) {st : PartialSchedule V C}
    {v₁ : V} {c₁ : C} (helig₁ : IsDispatchEligible P st v₁ c₁)
    {v : V} {c : C} (hnot : ¬ IsDispatchEligible P st v c) :
    ¬ IsDispatchEligible P (dispatchStep st v₁ c₁) v c := by
  intro helig'
  apply hnot
  rcases helig' with ⟨hv_not, hv_prec, hv_cap, hv_compat⟩
  refine ⟨fun h ↦ hv_not (Finset.mem_insert_of_mem h), fun u hadj ↦ ?_, fun l ↦ ?_, hv_compat⟩
  · obtain ⟨hu_done, hu_end⟩ := hv_prec u hadj
    rcases Finset.mem_insert.mp hu_done with rfl | hu_old
    · have hact := P.actualTime_pos (hP.baseTime_pos u) helig₁.2.2.2
      simp only [dispatchStep_start, ↓reduceIte, dispatchStep_pool, dispatchStep_tCur] at hu_end
      linarith
    · have hne : u ≠ v₁ := fun h ↦ helig₁.1 (h ▸ hu_old)
      simp only [dispatchStep_start, dispatchStep_pool, dispatchStep_tCur,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hu_end
      exact ⟨hu_old, hu_end⟩
  · have hsub : partialActiveTasks P st st.tCur c ⊆
        partialActiveTasks P (dispatchStep st v₁ c₁) (dispatchStep st v₁ c₁).tCur c := by
      intro u hu
      rw [mem_partialActiveTasks] at hu ⊢
      have hne : u ≠ v₁ := fun h ↦ helig₁.1 (h ▸ hu.1)
      simp only [dispatchStep_done, dispatchStep_pool, dispatchStep_start, dispatchStep_tCur,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hP.demand_nonneg z l
    exact (add_le_add_right hsum (P.demand v l)).trans (hv_cap l)

private lemma eligible_dispatchStep_of_ne [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {st : PartialSchedule V C} {v₁ v₂ : V} {c₁ c₂ : C}
    (hvne : v₂ ≠ v₁) (hcne : c₁ ≠ c₂)
    (helig₁ : IsDispatchEligible P st v₁ c₁) (helig₂ : IsDispatchEligible P st v₂ c₂) :
    IsDispatchEligible P (dispatchStep st v₁ c₁) v₂ c₂ := by
  rcases helig₂ with ⟨hv2_not, hv2_prec, hv2_cap, hv2_compat⟩
  refine ⟨Finset.mem_insert.not.mpr (not_or.mpr ⟨hvne, hv2_not⟩), fun u hadj ↦ ?_,
    fun l ↦ ?_, hv2_compat⟩
  · obtain ⟨hu_done, hu_end⟩ := hv2_prec u hadj
    have hne : u ≠ v₁ := fun h ↦ helig₁.1 (h ▸ hu_done)
    simp only [dispatchStep_done, dispatchStep_start, dispatchStep_pool, dispatchStep_tCur,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    exact ⟨Finset.mem_insert_of_mem hu_done, hu_end⟩
  · have heq : partialActiveTasks P (dispatchStep st v₁ c₁) (dispatchStep st v₁ c₁).tCur c₂ =
        partialActiveTasks P st st.tCur c₂ := by
      ext u
      rw [mem_partialActiveTasks, mem_partialActiveTasks]
      simp only [dispatchStep_done, Finset.mem_insert, dispatchStep_pool, dispatchStep_start,
        dispatchStep_tCur]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | hu, hp, h1, h2⟩
        · simp [hcne] at hp
        · have hne : u ≠ v₁ := fun h ↦ helig₁.1 (h ▸ hu)
          simp only [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hp h1 h2
          exact ⟨hu, hp, h1, h2⟩
      · rintro ⟨hu, hp, h1, h2⟩
        have hne : u ≠ v₁ := fun h ↦ helig₁.1 (h ▸ hu)
        simp only [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        exact ⟨Or.inr hu, hp, h1, h2⟩
    rw [heq]
    exact hv2_cap l

private lemma dispatchStep_comm [DecidableEq V] (st : PartialSchedule V C) {v₁ v₂ : V}
    (hne : v₁ ≠ v₂) (c₁ c₂ : C) :
    dispatchStep (dispatchStep st v₁ c₁) v₂ c₂ = dispatchStep (dispatchStep st v₂ c₂) v₁ c₁ := by
  ext u
  · simp
  · simp [Finset.insert_comm]
  · simp only [dispatchStep_start, dispatchStep_tCur]
    by_cases h1 : u = v₁ <;> by_cases h2 : u = v₂ <;> simp [h1, h2, hne, hne.symm]
  · simp only [dispatchStep_pool]
    by_cases h1 : u = v₁ <;> by_cases h2 : u = v₂ <;> simp [h1, h2, hne, hne.symm]

private lemma listScheduleSteps_of_step_eq [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) {st : PartialSchedule V C}
    (hstep : listScheduleStep P ω st = st) (k : ℕ) :
    listScheduleSteps P ω k st = st := by
  induction k with
  | zero => rfl
  | succ k ih => rw [listScheduleSteps, hstep, ih]

private lemma listScheduleSteps_congr_adjSwap [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) {ω₁ ω₂ : List (V × C)}
    (hnd₁ : (ω₁.map Prod.fst).Nodup) (hswap : ActionSeqAdjSwap P ω₁ ω₂) :
    ∀ (k : ℕ) (st : PartialSchedule V C),
      st.IsSound P → schedulePotential P st ≤ k →
      listScheduleSteps P ω₁ k st = listScheduleSteps P ω₂ k st := by
  rcases hswap with ⟨l₁, l₂, v₁, v₂, c₁, c₂, hne⟩
  have hvne : v₁ ≠ v₂ := by
    have hnd_mid : ((v₁ :: v₂ :: l₂.map Prod.fst)).Nodup := by
      have h1 := hnd₁
      rw [List.map_append, List.nodup_append] at h1
      simpa using h1.2.1
    exact (List.nodup_cons.mp hnd_mid).1 ∘ (by rintro rfl; exact List.mem_cons_self)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro st hs hpot
    cases k with
    | zero =>
      have hd := schedulePotential_eq_zero_iff (Nat.le_zero.mp hpot)
      rw [listScheduleSteps_of_done_univ _ _ 0 hd, listScheduleSteps_of_done_univ _ _ 0 hd]
    | succ k' =>
      by_cases hd : st.done = Finset.univ
      · rw [listScheduleSteps_of_done_univ _ _ (k' + 1) hd,
          listScheduleSteps_of_done_univ _ _ (k' + 1) hd]
      · let p : V × C → Bool := fun a ↦
          @decide (IsDispatchEligible P st a.1 a.2) (Classical.propDecidable _)
        have hp_iff : ∀ a, p a = true ↔ IsDispatchEligible P st a.1 a.2 := by
          intro a; simp [p]
        by_cases hl1 : ∃ a ∈ l₁, p a = true
        · have hl1_some : l₁.find? p ≠ none := by
            obtain ⟨a, ha, hpa⟩ := hl1
            intro hnone
            exact absurd hpa (List.find?_eq_none.mp hnone a ha)
          obtain ⟨a, ha_find⟩ := Option.ne_none_iff_exists'.mp hl1_some
          have hstep1 : listScheduleStep P (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂) st =
              dispatchStep st a.1 a.2 := by
            rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim,
              List.find?_append, ha_find]; rfl
          have hstep2 : listScheduleStep P (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂) st =
              dispatchStep st a.1 a.2 := by
            rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim,
              List.find?_append, ha_find]; rfl
          have helig : IsDispatchEligible P st a.1 a.2 :=
            (hp_iff a).mp (List.find?_some ha_find)
          have hle_pot : schedulePotential P (dispatchStep st a.1 a.2) ≤ k' := by
            have h1 : (dispatchStep st a.1 a.2).done.card = st.done.card + 1 :=
              Finset.card_insert_of_notMem helig.1
            have h2 := completedTasks_card_dispatchStep (c := a.2) P st helig.1
            dsimp only [schedulePotential] at hpot ⊢; rw [h1]
            have hlt : st.done.card < Fintype.card V := by
              by_contra hnot
              exact hd (Finset.eq_univ_of_card st.done
                (le_antisymm (Finset.card_le_univ _) (not_lt.mp hnot)))
            omega
          rw [listScheduleSteps, listScheduleSteps, hstep1, hstep2]
          exact ih k' (Nat.lt_succ_self k') (dispatchStep st a.1 a.2)
            (hs.dispatchStep hP helig) hle_pot
        · have hl1_none : l₁.find? p = none := by
            rw [List.find?_eq_none]
            intro a ha hpa
            exact hl1 ⟨a, ha, hpa⟩
          by_cases h1 : IsDispatchEligible P st v₁ c₁ <;>
            by_cases h2 : IsDispatchEligible P st v₂ c₂
          · have hk2 : 1 ≤ k' := by
              have hnot1 : v₁ ∉ st.done := h1.1
              have hnot2 : v₂ ∉ st.done := h2.1
              have hcard_le : (insert v₁ (insert v₂ st.done)).card ≤ Fintype.card V :=
                Finset.card_le_univ _
              rw [Finset.card_insert_of_notMem (by simp [hvne, hnot1]),
                Finset.card_insert_of_notMem hnot2] at hcard_le
              dsimp only [schedulePotential] at hpot
              omega
            obtain ⟨k'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
            have hfind1 : (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂).find? p = some (v₁, c₁) := by
              rw [List.find?_append, hl1_none, Option.none_or,
                List.find?_cons_of_pos ((hp_iff (v₁, c₁)).mpr h1)]
            have hfind2 : (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂).find? p = some (v₂, c₂) := by
              rw [List.find?_append, hl1_none, Option.none_or,
                List.find?_cons_of_pos ((hp_iff (v₂, c₂)).mpr h2)]
            let st1 := dispatchStep st v₁ c₁
            let st2 := dispatchStep st v₂ c₂
            have hd1 : st1.done ≠ Finset.univ := by
              intro heq
              have hv2_in : v₂ ∈ st1.done := heq ▸ Finset.mem_univ v₂
              simp only [st1, dispatchStep_done, Finset.mem_insert, hvne.symm, false_or] at hv2_in
              exact h2.1 hv2_in
            have hd2 : st2.done ≠ Finset.univ := by
              intro heq
              have hv1_in : v₁ ∈ st2.done := heq ▸ Finset.mem_univ v₁
              simp only [st2, dispatchStep_done, Finset.mem_insert, hvne, false_or] at hv1_in
              exact h1.1 hv1_in
            let p1 : V × C → Bool := fun a ↦
              @decide (IsDispatchEligible P st1 a.1 a.2) (Classical.propDecidable _)
            let p2 : V × C → Bool := fun a ↦
              @decide (IsDispatchEligible P st2 a.1 a.2) (Classical.propDecidable _)
            have hl1_1 : l₁.find? p1 = none := by
              rw [List.find?_eq_none]
              intro a ha hpa
              have hnot_a : ¬ IsDispatchEligible P st a.1 a.2 :=
                fun h ↦ hl1 ⟨a, ha, (hp_iff a).mpr h⟩
              exact not_eligible_dispatchStep_of_not_eligible hP h1 hnot_a
                (@of_decide_eq_true _ (Classical.propDecidable _) hpa)
            have hl1_2 : l₁.find? p2 = none := by
              rw [List.find?_eq_none]
              intro a ha hpa
              have hnot_a : ¬ IsDispatchEligible P st a.1 a.2 :=
                fun h ↦ hl1 ⟨a, ha, (hp_iff a).mpr h⟩
              exact not_eligible_dispatchStep_of_not_eligible hP h2 hnot_a
                (@of_decide_eq_true _ (Classical.propDecidable _) hpa)
            have hv1_not1 : p1 (v₁, c₁) = false := by
              simp only [p1, decide_eq_false_iff_not, isDispatchEligible_iff, dispatchStep_done,
                Finset.mem_insert, true_or, not_true_eq_false, false_and, not_false_eq_true, st1]
            have hv2_not2 : p2 (v₂, c₂) = false := by
              simp only [p2, decide_eq_false_iff_not, isDispatchEligible_iff, dispatchStep_done,
                Finset.mem_insert, true_or, not_true_eq_false, false_and, not_false_eq_true, st2]
            have hv2_elig1 : p1 (v₂, c₂) = true :=
              @decide_eq_true _ (Classical.propDecidable _)
                (eligible_dispatchStep_of_ne hvne.symm hne h1 h2)
            have hv1_elig2 : p2 (v₁, c₁) = true :=
              @decide_eq_true _ (Classical.propDecidable _)
                (eligible_dispatchStep_of_ne hvne hne.symm h2 h1)
            have hs1 : st1.IsSound P := hs.dispatchStep hP h1
            have hs12 : (dispatchStep st1 v₂ c₂).IsSound P :=
              hs1.dispatchStep hP (@of_decide_eq_true _ (Classical.propDecidable _) hv2_elig1)
            have hstep_1a : listScheduleStep P (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂) st = st1 := by
              rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hfind1]
            have hstep_1b : listScheduleStep P (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂) st1 =
                dispatchStep st1 v₂ c₂ := by
              rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd1 h).elim, List.find?_append,
                hl1_1, Option.none_or,
                List.find?_cons_of_neg (by change ¬ p1 (v₁, c₁) = true; rw [hv1_not1]; decide),
                List.find?_cons_of_pos hv2_elig1]
            have hstep_2a : listScheduleStep P (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂) st = st2 := by
              rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hfind2]
            have hstep_2b : listScheduleStep P (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂) st2 =
                dispatchStep st2 v₁ c₁ := by
              rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd2 h).elim, List.find?_append,
                hl1_2, Option.none_or,
                List.find?_cons_of_neg (by change ¬ p2 (v₂, c₂) = true; rw [hv2_not2]; decide),
                List.find?_cons_of_pos hv1_elig2]
            have hcomm : dispatchStep st1 v₂ c₂ = dispatchStep st2 v₁ c₁ :=
              dispatchStep_comm st hvne c₁ c₂
            have hpot12 : schedulePotential P (dispatchStep st1 v₂ c₂) ≤ k'' := by
              have hcard_eq : (dispatchStep st1 v₂ c₂).done.card = st.done.card + 2 := by
                rw [dispatchStep_done, dispatchStep_done,
                  Finset.card_insert_of_notMem (by simp [hvne.symm, h2.1]),
                  Finset.card_insert_of_notMem h1.1]
              have hcomp_le := (completedTasks_card_dispatchStep (c := c₁) P st h1.1).trans
                (completedTasks_card_dispatchStep (c := c₂) P st1
                  (Finset.mem_insert.not.mpr (not_or.mpr ⟨hvne.symm, h2.1⟩)))
              have hlt2 : st.done.card + 2 ≤ Fintype.card V := by
                rw [← hcard_eq]; exact Finset.card_le_univ _
              dsimp only [schedulePotential] at hpot ⊢
              rw [hcard_eq]
              omega
            rw [Nat.succ_eq_add_one, listScheduleSteps, hstep_1a, listScheduleSteps, hstep_1b,
              listScheduleSteps, hstep_2a, listScheduleSteps, hstep_2b, ← hcomm]
            exact ih k'' (by omega) (dispatchStep st1 v₂ c₂) hs12 hpot12
          · have hfind1 : (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂).find? p = some (v₁, c₁) := by
              rw [List.find?_append, hl1_none, Option.none_or,
                List.find?_cons_of_pos ((hp_iff (v₁, c₁)).mpr h1)]
            have hfind2 : (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂).find? p = some (v₁, c₁) := by
              rw [List.find?_append, hl1_none, Option.none_or,
                List.find?_cons_of_neg (fun hp ↦ h2 ((hp_iff (v₂, c₂)).mp hp)),
                List.find?_cons_of_pos ((hp_iff (v₁, c₁)).mpr h1)]
            have hpot' : schedulePotential P (dispatchStep st v₁ c₁) ≤ k' := by
              have hc : (dispatchStep st v₁ c₁).done.card = st.done.card + 1 :=
                Finset.card_insert_of_notMem h1.1
              have hc2 := completedTasks_card_dispatchStep (c := c₁) P st h1.1
              have hlt : st.done.card < Fintype.card V := by
                by_contra hnot
                exact hd (Finset.eq_univ_of_card st.done
                  (le_antisymm (Finset.card_le_univ _) (not_lt.mp hnot)))
              dsimp only [schedulePotential] at hpot ⊢; rw [hc]; omega
            rw [listScheduleSteps, listScheduleSteps,
              listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hfind1,
              listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hfind2]
            exact ih k' (Nat.lt_succ_self k') (dispatchStep st v₁ c₁) (hs.dispatchStep hP h1) hpot'
          · have hfind1 : (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂).find? p = some (v₂, c₂) := by
              rw [List.find?_append, hl1_none, Option.none_or,
                List.find?_cons_of_neg (fun hp ↦ h1 ((hp_iff (v₁, c₁)).mp hp)),
                List.find?_cons_of_pos ((hp_iff (v₂, c₂)).mpr h2)]
            have hfind2 : (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂).find? p = some (v₂, c₂) := by
              rw [List.find?_append, hl1_none, Option.none_or,
                List.find?_cons_of_pos ((hp_iff (v₂, c₂)).mpr h2)]
            have hpot' : schedulePotential P (dispatchStep st v₂ c₂) ≤ k' := by
              have hc : (dispatchStep st v₂ c₂).done.card = st.done.card + 1 :=
                Finset.card_insert_of_notMem h2.1
              have hc2 := completedTasks_card_dispatchStep (c := c₂) P st h2.1
              have hlt : st.done.card < Fintype.card V := by
                by_contra hnot
                exact hd (Finset.eq_univ_of_card st.done
                  (le_antisymm (Finset.card_le_univ _) (not_lt.mp hnot)))
              dsimp only [schedulePotential] at hpot ⊢; rw [hc]; omega
            rw [listScheduleSteps, listScheduleSteps,
              listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hfind1,
              listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hfind2]
            exact ih k' (Nat.lt_succ_self k') (dispatchStep st v₂ c₂) (hs.dispatchStep hP h2) hpot'
          · have hfind_eq : (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂).find? p =
                (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂).find? p := by
              rw [List.find?_append, List.find?_append, hl1_none, Option.none_or, Option.none_or,
                List.find?_cons_of_neg (fun hp ↦ h1 ((hp_iff (v₁, c₁)).mp hp)),
                List.find?_cons_of_neg (fun hp ↦ h2 ((hp_iff (v₂, c₂)).mp hp)),
                List.find?_cons_of_neg (fun hp ↦ h2 ((hp_iff (v₂, c₂)).mp hp)),
                List.find?_cons_of_neg (fun hp ↦ h1 ((hp_iff (v₁, c₁)).mp hp))]
            have hstep_eq : listScheduleStep P (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂) st =
                listScheduleStep P (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂) st := by
              rw [listScheduleStep, listScheduleStep,
                ite_eq_right_iff.mpr fun h ↦ (hd h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hfind_eq]
            cases hres : (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂).find? p with
            | some a =>
              have helig : IsDispatchEligible P st a.1 a.2 := (hp_iff a).mp (List.find?_some hres)
              have hstep_val : listScheduleStep P (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂) st =
                  dispatchStep st a.1 a.2 := by
                rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hres]
              have hpot' : schedulePotential P (dispatchStep st a.1 a.2) ≤ k' := by
                have hc : (dispatchStep st a.1 a.2).done.card = st.done.card + 1 :=
                  Finset.card_insert_of_notMem helig.1
                have hc2 := completedTasks_card_dispatchStep (c := a.2) P st helig.1
                have hlt : st.done.card < Fintype.card V := by
                  by_contra hnot
                  exact hd (Finset.eq_univ_of_card st.done
                    (le_antisymm (Finset.card_le_univ _) (not_lt.mp hnot)))
                dsimp only [schedulePotential] at hpot ⊢; rw [hc]; omega
              rw [listScheduleSteps, listScheduleSteps, hstep_eq, hstep_val]
              exact ih k' (Nat.lt_succ_self k') (dispatchStep st a.1 a.2)
                (hs.dispatchStep hP helig) hpot'
            | none =>
              have hstep_val : listScheduleStep P (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂) st =
                  if @decide (HasRunningTask P st) (Classical.propDecidable _) then
                    advanceStep P st
                  else st := by
                rw [listScheduleStep, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, hres]
              by_cases hrun : HasRunningTask P st
              · have hstep_adv : listScheduleStep P (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂) st =
                    advanceStep P st := by
                  rw [hstep_val]
                  exact ite_eq_left_iff.mpr fun h ↦
                    (h (@decide_eq_true _ (Classical.propDecidable _) hrun)).elim
                have hlt := completedTasks_card_lt_advanceStep P st hrun
                have hle2 : (completedTasks P (advanceStep P st)).card ≤ Fintype.card V :=
                  Finset.card_le_univ _
                have hpot' : schedulePotential P (advanceStep P st) ≤ k' := by
                  dsimp only [schedulePotential] at hpot ⊢; rw [advanceStep_done]; omega
                rw [listScheduleSteps, listScheduleSteps, hstep_eq, hstep_adv]
                exact ih k' (Nat.lt_succ_self k') (advanceStep P st) hs.advanceStep hpot'
              · have hstep2_st : listScheduleStep P (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂) st = st := by
                  rw [hstep_val]
                  exact ite_eq_right_iff.mpr fun h ↦
                    (hrun (@of_decide_eq_true _ (Classical.propDecidable _) h)).elim
                have hstep1_st : listScheduleStep P (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂) st = st :=
                  hstep_eq.trans hstep2_st
                rw [listScheduleSteps, listScheduleSteps, hstep1_st, hstep2_st,
                  listScheduleSteps_of_step_eq P _ hstep1_st k',
                  listScheduleSteps_of_step_eq P _ hstep2_st k']

/-- Cross-pool swap invariance of `listSchedule`: `ActionSeqRel P`-equivalent valid action
sequences produce the exact same schedule under `listSchedule`. -/
theorem listSchedule_congr_actionSeqRel [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty C]
    {P : Problem V C r} (hP : P.IsWellFormed) {ω₁ ω₂ : List (V × C)} (hω₁ : IsActionSeq P ω₁)
    (hrel : ActionSeqRel P ω₁ ω₂) : listSchedule P ω₁ = listSchedule P ω₂ := by
  induction hrel with
  | rel x y hxy =>
    have hpot : schedulePotential P (initPartialSchedule (V := V) (Classical.arbitrary C)) ≤
        2 * Fintype.card V := by
      dsimp only [schedulePotential]; omega
    rw [listSchedule_def, listSchedule_def,
      listScheduleSteps_congr_adjSwap hP hω₁.nodup hxy (2 * Fintype.card V)
        (initPartialSchedule (Classical.arbitrary C))
        (isSound_initPartialSchedule hP (Classical.arbitrary C)) hpot]
  | refl _ => rfl
  | symm x y hxy ih =>
    have hrel' : ActionSeqRel P x y := hxy
    exact (ih (hrel'.isActionSeq_iff.mpr hω₁)).symm
  | trans x y z hxy _ ih1 ih2 =>
    have hrel' : ActionSeqRel P x y := hxy
    exact (ih1 hω₁).trans (ih2 (hrel'.isActionSeq_iff.mp hω₁))

/-- List scheduling lifted onto schedule orders via `orderToActionSeq`. -/
noncomputable def listScheduleOnOrder [Fintype V] [DecidableEq V] [Fintype C]
    [LinearOrder C] [Nonempty C] {P : Problem V C r} {w : ScheduleOrder V C}
    (hw : IsScheduleOrder P w) : Schedule V C :=
  listSchedule P (orderToActionSeq hw)

lemma listScheduleOnOrder_def [Fintype V] [DecidableEq V] [Fintype C]
    [LinearOrder C] [Nonempty C] {P : Problem V C r} {w : ScheduleOrder V C}
    (hw : IsScheduleOrder P w) :
    listScheduleOnOrder hw = listSchedule P (orderToActionSeq hw) := by
  rw [listScheduleOnOrder]

/-- On any schedule order `w` satisfying `IsScheduleOrder P w`, `listScheduleOnOrder hw` produces
a feasible schedule. -/
theorem isFeasibleSchedule_listScheduleOnOrder [Fintype V] [DecidableEq V] [Fintype C]
    [LinearOrder C] [Nonempty C] {P : Problem V C r} (hP : P.IsWellFormed)
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) :
    IsFeasibleSchedule P (listScheduleOnOrder hw) := by
  rw [listScheduleOnOrder_def]
  exact isFeasibleSchedule_listSchedule hP (isActionSeq_orderToActionSeq hw)

/-- `listScheduleOnOrder` agrees with `listSchedule` on every action sequence `ω` via
`actionSeqToOrder`. -/
theorem listScheduleOnOrder_actionSeqToOrder [Fintype V] [DecidableEq V] [Fintype C]
    [LinearOrder C] [Nonempty C] {P : Problem V C r} (hP : P.IsWellFormed)
    {ω : List (V × C)} (hω : IsActionSeq P ω) :
    listScheduleOnOrder (isScheduleOrder_actionSeqToOrder hω) = listSchedule P ω := by
  rw [listScheduleOnOrder_def, orderToActionSeq_actionSeqToOrder]
  exact (listSchedule_congr_actionSeqRel hP hω (actionSeqRel_canonicalActionSeq P ω)).symm

end ListScheduling

end Papers.arxiv_2603_23249
