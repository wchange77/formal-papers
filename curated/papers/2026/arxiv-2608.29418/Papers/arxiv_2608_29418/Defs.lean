module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Active-Time Weighted-Throughput Scheduling: Core Model and Encodings

Core definitions for the discrete-time active-time scheduling problem with weighted throughput
maximization from Susanne Albers and G. Wessel van der Heijden, *Scheduling to Maximize Weighted
Throughput with an Active-Time Budget* (`arXiv:2608.29418`, Section 1).

## Main definitions

* `Job`: a job with integer release time `r_j`, integer deadline `d_j`, integer processing time
  `p_j`, and nonnegative integer weight `w_j`, together with its discrete window
  `W_j = Finset.Icc r_j d_j`.
* `Schedule`: a discrete-time preemptive schedule assigning each job a finite set of integer
  time slots, with active slots `activeSlots`, per-slot job set `slotJobs` (`A(t)`), feasibility
  `IsFeasible`, completed jobs `completed`, and weighted throughput `throughput`.
* `optThroughput` and `unboundedOptThroughput`: optimal weighted throughput for bounded capacity
  `m` and unbounded parallelism (`m = ∞`).
* `encJob`, `encActiveTimeInstance`, `encDecisionInstance`, `encDecisionInstanceUnaryK`,
  `encUnboundedDecision`, `encUnboundedDecisionUnaryK`, `encUnboundedOptUnaryK`: canonical
  multi-tape Turing-machine encodings for complexity-theoretic statements.

## Main results

* `Schedule.exists_normalized_of_isFeasible`: every feasible schedule can be normalized without
  increasing active slots or changing completed jobs so that every processed job is completed
  with exact processing count `p_j` (Section 1 w.l.o.g. normalization).
* `unboundedOptThroughput_eq_optThroughput_of_le`: when capacity `m ≥ n`, bounded-capacity
  optimal throughput coincides with unbounded-parallelism optimal throughput.
* `optThroughput_eq_totalWeight_iff`: optimal weighted throughput equals total weight if and only
  if all jobs can be completed within active-time budget `K`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Turing.MultiTapeTM

/-! ### Jobs and windows -/

/-- A job in the discrete-time active-time scheduling model with integer release time `release`,
integer deadline `deadline`, processing time `processingTime`, and nonnegative weight `weight`. -/
@[ext]
structure Job where
  /-- Release time `r_j`. -/
  release : ℤ
  /-- Deadline `d_j`. -/
  deadline : ℤ
  /-- Processing time `p_j`. -/
  processingTime : ℕ
  /-- Nonnegative weight `w_j`. -/
  weight : ℕ
  deriving DecidableEq, Repr

namespace Job

/-- The discrete time-slot window `W_j = [r_j, d_j] = {r_j, ..., d_j}` of a job. -/
def window (j : Job) : Finset ℤ := Finset.Icc j.release j.deadline

/-- Membership in a job's window. -/
@[simp]
theorem mem_window {j : Job} {t : ℤ} : t ∈ j.window ↔ j.release ≤ t ∧ t ≤ j.deadline := by
  simp [window]

/-- Cardinality of a nonempty job window `|W_j| = d_j - r_j + 1`. -/
theorem card_window {j : Job} (h : j.release ≤ j.deadline) :
    (j.window.card : ℤ) = j.deadline - j.release + 1 := by
  simp only [window, Int.card_Icc]
  omega

/-- Cardinality of a job window as a natural number. -/
theorem card_window_nat (j : Job) : j.window.card = (j.deadline + 1 - j.release).toNat := by
  simp [window, Int.card_Icc]

/-- A job is valid (non-degenerate and individually feasible) when it has positive processing
time fitting within its window. -/
def IsValid (j : Job) : Prop := 0 < j.processingTime ∧ j.processingTime ≤ j.window.card

/-- A job is valid with respect to budget `K` when `0 < p_j ≤ min K |W_j|`. -/
def IsFeasibleWithin (K : ℕ) (j : Job) : Prop :=
  0 < j.processingTime ∧ j.processingTime ≤ K ∧ j.processingTime ≤ j.window.card

/-- Characterization of `Job.IsFeasibleWithin`. -/
theorem isFeasibleWithin_iff {K : ℕ} {j : Job} :
    j.IsFeasibleWithin K ↔
      0 < j.processingTime ∧ j.processingTime ≤ K ∧ j.processingTime ≤ j.window.card := by
  rfl

end Job

/-- Total weight `∑_{j ∈ J} w_j` of a list of jobs. -/
def totalWeight (jobs : List Job) : ℕ :=
  (jobs.map Job.weight).sum

/-- Total weight as a `Finset` sum over job indices. -/
theorem totalWeight_eq_sum (jobs : List Job) :
    totalWeight jobs = ∑ i : Fin jobs.length, (jobs[i]).weight := by
  rw [totalWeight, Fin.sum_univ_def]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

/-! ### Bounded-capacity schedules -/

/-- A discrete-time preemptive schedule for `n` jobs, specifying for each job `i` the finite set
of integer time slots `slots i` in which job `i` receives one unit of processing. -/
@[ext]
structure Schedule (n : ℕ) where
  /-- The finite set of time slots assigned to each job. -/
  slots : Fin n → Finset ℤ

namespace Schedule

variable {n : ℕ}

/-- The empty schedule assigning no processing to any job. -/
def empty (n : ℕ) : Schedule n := ⟨fun _ ↦ ∅⟩

/-- The set `A(t)` of jobs processed in time slot `t`. -/
def slotJobs (S : Schedule n) (t : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ t ∈ S.slots i

/-- A job belongs to `A(t)` iff `t` is assigned to that job. -/
@[simp]
theorem mem_slotJobs {S : Schedule n} {t : ℤ} {i : Fin n} :
    i ∈ S.slotJobs t ↔ t ∈ S.slots i := by
  simp [slotJobs]

/-- The finite set of active time slots (slots in which at least one job is scheduled). -/
def activeSlots (S : Schedule n) : Finset ℤ :=
  Finset.univ.biUnion S.slots

/-- A time slot is active iff at least one job is scheduled in it. -/
theorem mem_activeSlots {S : Schedule n} {t : ℤ} :
    t ∈ S.activeSlots ↔ (S.slotJobs t).Nonempty := by
  simp [activeSlots, Finset.Nonempty, mem_slotJobs]

/-- A time slot is active iff it is assigned to at least one job. -/
theorem mem_activeSlots_iff_exists_slots {S : Schedule n} {t : ℤ} :
    t ∈ S.activeSlots ↔ ∃ i : Fin n, t ∈ S.slots i := by
  simp [activeSlots]

/-- Every slot assigned to a job is active. -/
theorem slots_subset_activeSlots (S : Schedule n) (i : Fin n) :
    S.slots i ⊆ S.activeSlots :=
  Finset.subset_biUnion_of_mem S.slots (Finset.mem_univ i)

/-- The empty schedule has no active slots. -/
@[simp]
theorem activeSlots_empty (n : ℕ) : (empty n).activeSlots = ∅ := by
  ext t
  simp [activeSlots, empty]

/-- The empty schedule processes no jobs in any slot. -/
@[simp]
theorem slotJobs_empty (n : ℕ) (t : ℤ) : (empty n).slotJobs t = ∅ := by
  simp [slotJobs, empty]

/-- Feasibility of a schedule for `jobs` with active-time budget `budget` and per-slot capacity
`capacity`: every job runs only within its window, at most `capacity` jobs run in each slot, and
at most `budget` slots are active. -/
structure IsFeasible (jobs : List Job) (budget capacity : ℕ) (S : Schedule jobs.length) : Prop where
  /-- Every job is processed only within its release-deadline window. -/
  in_window : ∀ i : Fin jobs.length, S.slots i ⊆ (jobs[i]).window
  /-- At most `capacity` jobs are processed simultaneously in each time slot. -/
  card_slotJobs_le : ∀ t : ℤ, (S.slotJobs t).card ≤ capacity
  /-- At most `budget` time slots are active. -/
  card_activeSlots_le : S.activeSlots.card ≤ budget

/-- The empty schedule is always feasible. -/
theorem isFeasible_empty (jobs : List Job) (budget capacity : ℕ) :
    (empty jobs.length).IsFeasible jobs budget capacity where
  in_window _ := Finset.empty_subset _
  card_slotJobs_le _ := by simp
  card_activeSlots_le := by simp

/-- The set of jobs completed by schedule `S` (receiving at least `p_j` processing slots). -/
def completed (jobs : List Job) (S : Schedule jobs.length) : Finset (Fin jobs.length) :=
  Finset.univ.filter fun i ↦ (jobs[i]).processingTime ≤ (S.slots i).card

/-- Membership in the set of completed jobs. -/
@[simp]
theorem mem_completed {jobs : List Job} {S : Schedule jobs.length} {i : Fin jobs.length} :
    i ∈ S.completed jobs ↔ (jobs[i]).processingTime ≤ (S.slots i).card := by
  simp [completed]

/-- Weighted throughput of a schedule: the total weight of completed jobs. -/
def throughput (jobs : List Job) (S : Schedule jobs.length) : ℕ :=
  ∑ i ∈ S.completed jobs, (jobs[i]).weight

/-- Weighted throughput equals the sum of weights of completed jobs. -/
theorem throughput_eq_sum (jobs : List Job) (S : Schedule jobs.length) :
    S.throughput jobs = ∑ i ∈ S.completed jobs, (jobs[i]).weight := by
  rfl

/-- Schedules with the same completed job set have equal weighted throughput. -/
theorem throughput_congr {jobs : List Job} {S₁ S₂ : Schedule jobs.length}
    (h : S₁.completed jobs = S₂.completed jobs) :
    S₁.throughput jobs = S₂.throughput jobs := by
  simp only [throughput_eq_sum, h]

/-- The throughput of any schedule is bounded above by the total weight of all jobs. -/
theorem throughput_le_totalWeight (jobs : List Job) (S : Schedule jobs.length) :
    S.throughput jobs ≤ totalWeight jobs := by
  rw [throughput, totalWeight_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A schedule is normalized when uncompleted jobs receive zero processing and completed jobs
receive exactly `p_j` units of processing. -/
def IsNormalized (jobs : List Job) (S : Schedule jobs.length) : Prop :=
  ∀ i : Fin jobs.length,
    if i ∈ S.completed jobs then (S.slots i).card = (jobs[i]).processingTime
    else S.slots i = ∅

/-- Characterization of `Schedule.IsNormalized`. -/
theorem isNormalized_iff {jobs : List Job} {S : Schedule jobs.length} :
    S.IsNormalized jobs ↔
      ∀ i : Fin jobs.length,
        if i ∈ S.completed jobs then (S.slots i).card = (jobs[i]).processingTime
        else S.slots i = ∅ := by
  rfl

/-- Every job processed in a normalized schedule is completed. -/
theorem completed_of_mem_slots_of_isNormalized {jobs : List Job} {S : Schedule jobs.length}
    (hnorm : S.IsNormalized jobs) {i : Fin jobs.length} {t : ℤ} (ht : t ∈ S.slots i) :
    i ∈ S.completed jobs := by
  by_contra hnot
  have h := hnorm i
  simp [hnot] at h
  simp [h] at ht

/-- Every feasible schedule can be normalized without activating additional time slots and
without changing the set of completed jobs or weighted throughput (Section 1 w.l.o.g. reduction). -/
theorem exists_normalized_of_isFeasible {jobs : List Job} {budget capacity : ℕ}
    {S : Schedule jobs.length} (hS : S.IsFeasible jobs budget capacity) :
    ∃ S' : Schedule jobs.length,
      S'.IsFeasible jobs budget capacity ∧
      S'.IsNormalized jobs ∧
      S'.activeSlots ⊆ S.activeSlots ∧
      S'.completed jobs = S.completed jobs ∧
      S'.throughput jobs = S.throughput jobs := by
  classical
  have htrim : ∀ i : Fin jobs.length,
      ∃ T : Finset ℤ, T ⊆ S.slots i ∧
        (if i ∈ S.completed jobs then T.card = (jobs[i]).processingTime else T = ∅) := by
    intro i
    by_cases hi : i ∈ S.completed jobs
    · obtain ⟨T, hTsub, hTcard⟩ :=
        Finset.exists_subset_card_eq (mem_completed.mp hi)
      exact ⟨T, hTsub, by simp [hi, hTcard]⟩
    · exact ⟨∅, Finset.empty_subset _, by simp [hi]⟩
  choose f hfsub hfspec using htrim
  let S' : Schedule jobs.length := ⟨f⟩
  have hsub_slots : ∀ i, S'.slots i ⊆ S.slots i := hfsub
  have hsub_slotJobs : ∀ t, S'.slotJobs t ⊆ S.slotJobs t := by
    intro t i hi
    exact mem_slotJobs.mpr (hsub_slots i (mem_slotJobs.mp hi))
  have hsub_active : S'.activeSlots ⊆ S.activeSlots := by
    intro t ht
    rw [mem_activeSlots] at ht ⊢
    exact ht.mono (hsub_slotJobs t)
  have hcomp : S'.completed jobs = S.completed jobs := by
    ext i
    by_cases hi : i ∈ S.completed jobs
    · have hcard : (S'.slots i).card = (jobs[i]).processingTime := by
        simpa [hi, S'] using hfspec i
      simp [hi, hcard]
    · have hempty : S'.slots i = ∅ := by simpa [hi, S'] using hfspec i
      have hpos : 0 < (jobs[i]).processingTime := by
        have hlt : (S.slots i).card < (jobs[i]).processingTime := by
          simpa [mem_completed] using hi
        omega
      simp only [mem_completed, hempty, Finset.card_empty, hi, iff_false]
      omega
  refine ⟨S', ?_, ?_, hsub_active, hcomp, by simp [throughput, hcomp]⟩
  · exact
      { in_window := fun i ↦ (hsub_slots i).trans (hS.in_window i)
        card_slotJobs_le := fun t ↦ (Finset.card_le_card (hsub_slotJobs t)).trans
          (hS.card_slotJobs_le t)
        card_activeSlots_le := (Finset.card_le_card hsub_active).trans hS.card_activeSlots_le }
  · intro i
    rw [hcomp]
    simpa [S'] using hfspec i

end Schedule

/-! ### Optimal weighted throughput -/

/-- Optimal weighted throughput for bounded capacity `capacity` and active-time budget `budget`. -/
noncomputable def optThroughput (jobs : List Job) (budget capacity : ℕ) : ℕ :=
  sSup {W : ℕ | ∃ S : Schedule jobs.length,
    S.IsFeasible jobs budget capacity ∧ S.throughput jobs = W}

private theorem optThroughput_set_nonempty (jobs : List Job) (budget capacity : ℕ) :
    {W : ℕ | ∃ S : Schedule jobs.length,
      S.IsFeasible jobs budget capacity ∧ S.throughput jobs = W}.Nonempty :=
  ⟨(Schedule.empty jobs.length).throughput jobs,
    Schedule.empty jobs.length, Schedule.isFeasible_empty jobs budget capacity, rfl⟩

private theorem optThroughput_set_bddAbove (jobs : List Job) (budget capacity : ℕ) :
    BddAbove {W : ℕ | ∃ S : Schedule jobs.length,
      S.IsFeasible jobs budget capacity ∧ S.throughput jobs = W} :=
  ⟨totalWeight jobs, by
    rintro W ⟨S, _, rfl⟩
    exact S.throughput_le_totalWeight jobs⟩

/-- A feasible schedule achieving the exact optimal weighted throughput always exists. -/
theorem exists_optimal_schedule (jobs : List Job) (budget capacity : ℕ) :
    ∃ S : Schedule jobs.length,
      S.IsFeasible jobs budget capacity ∧
      S.throughput jobs = optThroughput jobs budget capacity := by
  have hmem := Nat.sSup_mem (optThroughput_set_nonempty jobs budget capacity)
    (optThroughput_set_bddAbove jobs budget capacity)
  simpa [optThroughput] using hmem

/-- Every feasible schedule has throughput at most `optThroughput`. -/
theorem Schedule.throughput_le_optThroughput {jobs : List Job} {budget capacity : ℕ}
    {S : Schedule jobs.length} (hS : S.IsFeasible jobs budget capacity) :
    S.throughput jobs ≤ optThroughput jobs budget capacity :=
  le_csSup (optThroughput_set_bddAbove jobs budget capacity) ⟨S, hS, rfl⟩

/-- Characterization of achieving throughput at least `target`. -/
theorem le_optThroughput_iff {jobs : List Job} {budget capacity target : ℕ} :
    target ≤ optThroughput jobs budget capacity ↔
      ∃ S : Schedule jobs.length,
        S.IsFeasible jobs budget capacity ∧ target ≤ S.throughput jobs := by
  constructor
  · intro h
    obtain ⟨S, hS, hEq⟩ := exists_optimal_schedule jobs budget capacity
    exact ⟨S, hS, hEq ▸ h⟩
  · rintro ⟨S, hS, hle⟩
    exact hle.trans (S.throughput_le_optThroughput hS)

/-- Recovery of classical active-time feasibility (Section 1): when all jobs have positive weight,
optimal weighted throughput equals total weight iff all jobs can be completed within budget `K`. -/
theorem optThroughput_eq_totalWeight_iff {jobs : List Job} {budget capacity : ℕ}
    (hw : ∀ i : Fin jobs.length, 0 < (jobs[i]).weight) :
    optThroughput jobs budget capacity = totalWeight jobs ↔
      ∃ S : Schedule jobs.length,
        S.IsFeasible jobs budget capacity ∧ S.completed jobs = Finset.univ := by
  constructor
  · intro hopt
    obtain ⟨S, hS, hEq⟩ := exists_optimal_schedule jobs budget capacity
    refine ⟨S, hS, ?_⟩
    rw [hopt, Schedule.throughput, totalWeight_eq_sum] at hEq
    by_contra hne
    have hss : S.completed jobs ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset hss
    have hlt : ∑ j ∈ S.completed jobs, (jobs[j]).weight <
        ∑ j : Fin jobs.length, (jobs[j]).weight := by
      have h1 : ∑ j ∈ S.completed jobs, (jobs[j]).weight + (jobs[i]).weight =
          ∑ j ∈ insert i (S.completed jobs), (jobs[j]).weight := by
        rw [Finset.sum_insert hi, add_comm]
      have h2 : ∑ j ∈ insert i (S.completed jobs), (jobs[j]).weight ≤
          ∑ j : Fin jobs.length, (jobs[j]).weight :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h3 := hw i
      omega
    omega
  · rintro ⟨S, hS, hall⟩
    apply le_antisymm
    · obtain ⟨S', _, hEq⟩ := exists_optimal_schedule jobs budget capacity
      exact hEq ▸ S'.throughput_le_totalWeight jobs
    · have hthr : S.throughput jobs = totalWeight jobs := by
        rw [Schedule.throughput, hall, totalWeight_eq_sum]
      exact hthr ▸ S.throughput_le_optThroughput hS

/-! ### Unbounded parallelism (`m = ∞`) -/

/-- Jobs completed by an active set of time slots `A` under unbounded parallelism (`m = ∞`):
job `j` is completed iff `|A ∩ W_j| ≥ p_j`. -/
def unboundedCompleted (jobs : List Job) (A : Finset ℤ) : Finset (Fin jobs.length) :=
  Finset.univ.filter fun i ↦ (jobs[i]).processingTime ≤ (A ∩ (jobs[i]).window).card

/-- Membership in `unboundedCompleted`. -/
@[simp]
theorem mem_unboundedCompleted {jobs : List Job} {A : Finset ℤ} {i : Fin jobs.length} :
    i ∈ unboundedCompleted jobs A ↔ (jobs[i]).processingTime ≤ (A ∩ (jobs[i]).window).card := by
  simp [unboundedCompleted]

/-- Weighted throughput achieved by an active slot set `A` under unbounded parallelism. -/
def unboundedThroughput (jobs : List Job) (A : Finset ℤ) : ℕ :=
  ∑ i ∈ unboundedCompleted jobs A, (jobs[i]).weight

/-- Unbounded throughput equals the sum of weights of completed jobs. -/
theorem unboundedThroughput_eq_sum (jobs : List Job) (A : Finset ℤ) :
    unboundedThroughput jobs A = ∑ i ∈ unboundedCompleted jobs A, (jobs[i]).weight := by
  rfl

/-- Active sets completing the same jobs achieve equal unbounded throughput. -/
theorem unboundedThroughput_congr {jobs : List Job} {A B : Finset ℤ}
    (h : unboundedCompleted jobs A = unboundedCompleted jobs B) :
    unboundedThroughput jobs A = unboundedThroughput jobs B := by
  simp only [unboundedThroughput_eq_sum, h]

/-- Unbounded throughput on the empty job list is zero. -/
@[simp]
theorem unboundedThroughput_nil (A : Finset ℤ) : unboundedThroughput [] A = 0 := by
  simp [unboundedThroughput_eq_sum]

/-- Monotonicity of `unboundedCompleted` in the active slot set. -/
theorem unboundedCompleted_mono {jobs : List Job} {A B : Finset ℤ} (h : A ⊆ B) :
    unboundedCompleted jobs A ⊆ unboundedCompleted jobs B := by
  intro i hi
  rw [mem_unboundedCompleted] at hi ⊢
  exact hi.trans (Finset.card_le_card (Finset.inter_subset_inter_right h))

/-- Monotonicity of `unboundedThroughput` in the active slot set. -/
@[gcongr]
theorem unboundedThroughput_mono {jobs : List Job} {A B : Finset ℤ} (h : A ⊆ B) :
    unboundedThroughput jobs A ≤ unboundedThroughput jobs B :=
  Finset.sum_le_sum_of_subset (unboundedCompleted_mono h)

/-- Unbounded throughput is bounded by total weight. -/
theorem unboundedThroughput_le_totalWeight (jobs : List Job) (A : Finset ℤ) :
    unboundedThroughput jobs A ≤ totalWeight jobs := by
  rw [unboundedThroughput, totalWeight_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Optimal weighted throughput under unbounded parallelism (`m = ∞`) with budget `budget`. -/
noncomputable def unboundedOptThroughput (jobs : List Job) (budget : ℕ) : ℕ :=
  sSup {W : ℕ | ∃ A : Finset ℤ, A.card ≤ budget ∧ unboundedThroughput jobs A = W}

private theorem unboundedOptThroughput_set_nonempty (jobs : List Job) (budget : ℕ) :
    {W : ℕ | ∃ A : Finset ℤ, A.card ≤ budget ∧ unboundedThroughput jobs A = W}.Nonempty :=
  ⟨unboundedThroughput jobs ∅, ∅, by simp, rfl⟩

private theorem unboundedOptThroughput_set_bddAbove (jobs : List Job) (budget : ℕ) :
    BddAbove {W : ℕ | ∃ A : Finset ℤ, A.card ≤ budget ∧ unboundedThroughput jobs A = W} :=
  ⟨totalWeight jobs, by
    rintro W ⟨A, _, rfl⟩
    exact unboundedThroughput_le_totalWeight jobs A⟩

/-- An optimal active set of size at most `budget` always exists. -/
theorem exists_unbounded_optimal (jobs : List Job) (budget : ℕ) :
    ∃ A : Finset ℤ,
      A.card ≤ budget ∧ unboundedThroughput jobs A = unboundedOptThroughput jobs budget := by
  have hmem := Nat.sSup_mem (unboundedOptThroughput_set_nonempty jobs budget)
    (unboundedOptThroughput_set_bddAbove jobs budget)
  simpa [unboundedOptThroughput] using hmem

/-- Every active set of size at most `budget` achieves at most `unboundedOptThroughput`. -/
theorem unboundedThroughput_le_opt {jobs : List Job} {budget : ℕ} {A : Finset ℤ}
    (hA : A.card ≤ budget) :
    unboundedThroughput jobs A ≤ unboundedOptThroughput jobs budget :=
  le_csSup (unboundedOptThroughput_set_bddAbove jobs budget) ⟨A, hA, rfl⟩

/-- Characterization of achieving unbounded throughput at least `target`. -/
theorem le_unboundedOptThroughput_iff {jobs : List Job} {budget target : ℕ} :
    target ≤ unboundedOptThroughput jobs budget ↔
      ∃ A : Finset ℤ, A.card ≤ budget ∧ target ≤ unboundedThroughput jobs A := by
  constructor
  · intro h
    obtain ⟨A, hA, hEq⟩ := exists_unbounded_optimal jobs budget
    exact ⟨A, hA, hEq ▸ h⟩
  · rintro ⟨A, hA, hle⟩
    exact hle.trans (unboundedThroughput_le_opt hA)

/-- Any schedule with bounded capacity `m` induces an unbounded-parallelism active set of no
smaller throughput. -/
theorem Schedule.throughput_le_unboundedThroughput {jobs : List Job} {budget capacity : ℕ}
    {S : Schedule jobs.length} (hS : S.IsFeasible jobs budget capacity) :
    S.throughput jobs ≤ unboundedThroughput jobs S.activeSlots := by
  refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
  rw [Schedule.mem_completed] at hi
  rw [mem_unboundedCompleted]
  have hsub : S.slots i ⊆ S.activeSlots ∩ (jobs[i]).window :=
    Finset.subset_inter (S.slots_subset_activeSlots i) (hS.in_window i)
  exact hi.trans (Finset.card_le_card hsub)

/-- For any capacity `m ≥ n`, bounded-capacity optimal throughput equals unbounded-parallelism
optimal throughput. -/
theorem unboundedOptThroughput_eq_optThroughput_of_le {jobs : List Job} {budget capacity : ℕ}
    (hcap : jobs.length ≤ capacity) :
    unboundedOptThroughput jobs budget = optThroughput jobs budget capacity := by
  apply le_antisymm
  · obtain ⟨A, hA, hEq⟩ := exists_unbounded_optimal jobs budget
    rw [← hEq]
    let S : Schedule jobs.length := ⟨fun i ↦ A ∩ (jobs[i]).window⟩
    have hfeas : S.IsFeasible jobs budget capacity :=
      { in_window := fun _ ↦ Finset.inter_subset_right
        card_slotJobs_le := fun t ↦
          (Finset.card_le_univ (S.slotJobs t)).trans (by simpa using hcap)
        card_activeSlots_le := by
          have hsub : S.activeSlots ⊆ A := by
            intro t ht
            rw [Schedule.mem_activeSlots] at ht
            obtain ⟨i, hi⟩ := ht
            exact (Finset.mem_inter.mp (Schedule.mem_slotJobs.mp hi)).1
          exact (Finset.card_le_card hsub).trans hA }
    have hthr : S.throughput jobs = unboundedThroughput jobs A := by
      simp [Schedule.throughput, Schedule.completed, unboundedThroughput, unboundedCompleted, S]
    exact hthr ▸ S.throughput_le_optThroughput hfeas
  · obtain ⟨S, hS, hEq⟩ := exists_optimal_schedule jobs budget capacity
    rw [← hEq]
    exact (S.throughput_le_unboundedThroughput hS).trans
      (unboundedThroughput_le_opt hS.card_activeSlots_le)

/-! ### Problem instances and Turing-machine encodings -/

/-- A full instance of bounded-capacity weighted-throughput active-time scheduling. -/
@[ext]
structure ActiveTimeInstance where
  /-- The list of jobs. -/
  jobs : List Job
  /-- Active-time budget `K`. -/
  budget : ℕ
  /-- Per-slot machine capacity `m`. -/
  capacity : ℕ
  deriving DecidableEq, Repr

/-- A decision instance of bounded-capacity weighted-throughput active-time scheduling. -/
@[ext]
structure DecisionInstance where
  /-- Underlying scheduling instance. -/
  inst : ActiveTimeInstance
  /-- Target weighted throughput threshold. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- An optimization instance of unbounded-parallelism weighted-throughput active-time scheduling. -/
@[ext]
structure UnboundedOptInstance where
  /-- The list of jobs. -/
  jobs : List Job
  /-- Active-time budget `K`. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- A decision instance of unbounded-parallelism weighted-throughput active-time scheduling. -/
@[ext]
structure UnboundedDecisionInstance where
  /-- The list of jobs. -/
  jobs : List Job
  /-- Active-time budget `K`. -/
  budget : ℕ
  /-- Target weighted throughput threshold. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of a `Job` as `(release, (deadline, (processingTime, weight)))`. -/
def encJob : Job ↪ List Bool :=
  ⟨fun j ↦ encPair encIntBin (encPair encIntBin (encPair encNat encNat))
      (j.release, (j.deadline, (j.processingTime, j.weight))),
    fun a b h ↦ by
      have h' := (encPair encIntBin (encPair encIntBin (encPair encNat encNat))).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl, rfl⟩
      rfl⟩

/-- Tuple unfolding of `encJob` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_job_toTuple :
    ComputableInPolyTime
      (fun j : Job ↦ (j.release, (j.deadline, (j.processingTime, j.weight))))
      encJob (encPair encIntBin (encPair encIntBin (encPair encNat encNat))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Constructing a `Job` from its encoded tuple is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_job_ofTuple :
    ComputableInPolyTime
      (fun t : ℤ × ℤ × ℕ × ℕ ↦ (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : Job))
      (encPair encIntBin (encPair encIntBin (encPair encNat encNat))) encJob :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Projecting `Job.release` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_job_release :
    ComputableInPolyTime Job.release encJob encIntBin :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_job_toTuple

/-- Projecting `Job.deadline` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_job_deadline :
    ComputableInPolyTime Job.deadline encJob encIntBin :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_job_toTuple

/-- Projecting `Job.processingTime` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_job_processingTime :
    ComputableInPolyTime Job.processingTime encJob encNat :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp
    computableInPolyTime_job_toTuple

/-- Projecting `Job.weight` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_job_weight :
    ComputableInPolyTime Job.weight encJob encNat :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp
    computableInPolyTime_job_toTuple

/-- `Job.mk` is polynomial-time from polynomial-time field maps. -/
theorem computableInPolyTime_job_mk {α : Type} {encIn : α ↪ List Bool}
    {r d : α → ℤ} {p w : α → ℕ}
    (hr : ComputableInPolyTime r encIn encIntBin)
    (hd : ComputableInPolyTime d encIn encIntBin)
    (hp : ComputableInPolyTime p encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨r a, d a, p a, w a⟩ : Job)) encIn encJob :=
  (hr.prod (hd.prod (hp.prod hw))).of_enc_eq fun _ ↦ rfl

/-- Binary encoding of `ActiveTimeInstance` as `(jobs, (budget, capacity))`. -/
def encActiveTimeInstance : ActiveTimeInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList encJob) (encPair encNat encNat)
      (x.jobs, (x.budget, x.capacity)),
    fun a b h ↦ by
      have h' := (encPair (encList encJob) (encPair encNat encNat)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- Unary-budget encoding of `ActiveTimeInstance` as `(jobs, (budget, capacity))` with `budget`
in unary and `jobs`, `capacity` in binary. -/
def encActiveTimeInstanceUnaryK : ActiveTimeInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList encJob) (encPair encUnary encNat)
      (x.jobs, (x.budget, x.capacity)),
    fun a b h ↦ by
      have h' := (encPair (encList encJob) (encPair encUnary encNat)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- Binary encoding of `DecisionInstance` as `(inst, target)`. -/
def encDecisionInstance : DecisionInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encActiveTimeInstance encNat (x.inst, x.target),
    fun a b h ↦ by
      have h' := (encPair encActiveTimeInstance encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩
      rfl⟩

/-- Unary-budget encoding of `DecisionInstance` as `(inst, target)` with `budget` in unary. -/
def encDecisionInstanceUnaryK : DecisionInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encActiveTimeInstanceUnaryK encNat (x.inst, x.target),
    fun a b h ↦ by
      have h' := (encPair encActiveTimeInstanceUnaryK encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩
      rfl⟩

/-- Unary-budget encoding of `UnboundedOptInstance` as `(jobs, budget)`. -/
def encUnboundedOptUnaryK : UnboundedOptInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList encJob) encUnary (x.jobs, x.budget),
    fun a b h ↦ by
      have h' := (encPair (encList encJob) encUnary).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩
      rfl⟩

/-- Binary encoding of `UnboundedDecisionInstance` as `(jobs, (budget, target))`. -/
def encUnboundedDecision : UnboundedDecisionInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList encJob) (encPair encNat encNat) (x.jobs, (x.budget, x.target)),
    fun a b h ↦ by
      have h' := (encPair (encList encJob) (encPair encNat encNat)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- Unary-budget encoding of `UnboundedDecisionInstance` as `(jobs, (budget, target))`. -/
def encUnboundedDecisionUnaryK : UnboundedDecisionInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList encJob) (encPair encUnary encNat) (x.jobs, (x.budget, x.target)),
    fun a b h ↦ by
      have h' := (encPair (encList encJob) (encPair encUnary encNat)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

private theorem computableInPolyTime_unboundedOpt_toTuple :
    ComputableInPolyTime (fun x : UnboundedOptInstance ↦ (x.jobs, x.budget))
      encUnboundedOptUnaryK (encPair (encList encJob) encUnary) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_unboundedOpt_ofTuple :
    ComputableInPolyTime (fun p : List Job × ℕ ↦ (⟨p.1, p.2⟩ : UnboundedOptInstance))
      (encPair (encList encJob) encUnary) encUnboundedOptUnaryK :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- `UnboundedOptInstance.jobs` is polynomial-time under `encUnboundedOptUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_unboundedOpt_jobs :
    ComputableInPolyTime UnboundedOptInstance.jobs encUnboundedOptUnaryK (encList encJob) :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_unboundedOpt_toTuple

/-- `UnboundedOptInstance.budget` (unary) is polynomial-time under `encUnboundedOptUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_unboundedOpt_budget :
    ComputableInPolyTime UnboundedOptInstance.budget encUnboundedOptUnaryK encUnary :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_unboundedOpt_toTuple

/-- `UnboundedOptInstance.mk` is polynomial-time under `encUnboundedOptUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_unboundedOpt_mk {α : Type} {encIn : α ↪ List Bool}
    {jobs : α → List Job} {budget : α → ℕ}
    (hj : ComputableInPolyTime jobs encIn (encList encJob))
    (hb : ComputableInPolyTime budget encIn encUnary) :
    ComputableInPolyTime (fun a ↦ (⟨jobs a, budget a⟩ : UnboundedOptInstance))
      encIn encUnboundedOptUnaryK :=
  computableInPolyTime_unboundedOpt_ofTuple.comp (hj.prod hb)

private theorem computableInPolyTime_unboundedDecision_ofTuple :
    ComputableInPolyTime
      (fun p : List Job × ℕ × ℕ ↦ (⟨p.1, p.2.1, p.2.2⟩ : UnboundedDecisionInstance))
      (encPair (encList encJob) (encPair encNat encNat)) encUnboundedDecision :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_unboundedDecisionUnaryK_toTuple :
    ComputableInPolyTime
      (fun x : UnboundedDecisionInstance ↦ (x.jobs, (x.budget, x.target)))
      encUnboundedDecisionUnaryK (encPair (encList encJob) (encPair encUnary encNat)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_unboundedDecisionUnaryK_ofTuple :
    ComputableInPolyTime
      (fun p : List Job × ℕ × ℕ ↦ (⟨p.1, p.2.1, p.2.2⟩ : UnboundedDecisionInstance))
      (encPair (encList encJob) (encPair encUnary encNat)) encUnboundedDecisionUnaryK :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- `UnboundedDecisionInstance.mk` is polynomial-time under binary `encUnboundedDecision`. -/
@[fun_prop]
theorem computableInPolyTime_unboundedDecision_mk {α : Type} {encIn : α ↪ List Bool}
    {jobs : α → List Job} {budget target : α → ℕ}
    (hj : ComputableInPolyTime jobs encIn (encList encJob))
    (hb : ComputableInPolyTime budget encIn encNat)
    (ht : ComputableInPolyTime target encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨jobs a, budget a, target a⟩ : UnboundedDecisionInstance))
      encIn encUnboundedDecision :=
  computableInPolyTime_unboundedDecision_ofTuple.comp (hj.prod (hb.prod ht))

/-- `UnboundedDecisionInstance.mk` is polynomial-time under unary-budget
`encUnboundedDecisionUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_unboundedDecisionUnaryK_mk {α : Type} {encIn : α ↪ List Bool}
    {jobs : α → List Job} {budget target : α → ℕ}
    (hj : ComputableInPolyTime jobs encIn (encList encJob))
    (hb : ComputableInPolyTime budget encIn encUnary)
    (ht : ComputableInPolyTime target encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨jobs a, budget a, target a⟩ : UnboundedDecisionInstance))
      encIn encUnboundedDecisionUnaryK :=
  computableInPolyTime_unboundedDecisionUnaryK_ofTuple.comp (hj.prod (hb.prod ht))

/-- `UnboundedDecisionInstance.jobs` is polynomial-time under `encUnboundedDecisionUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_unboundedDecisionUnaryK_jobs :
    ComputableInPolyTime UnboundedDecisionInstance.jobs encUnboundedDecisionUnaryK
      (encList encJob) :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_unboundedDecisionUnaryK_toTuple

/-- `UnboundedDecisionInstance.budget` is polynomial-time under `encUnboundedDecisionUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_unboundedDecisionUnaryK_budget :
    ComputableInPolyTime UnboundedDecisionInstance.budget encUnboundedDecisionUnaryK encUnary :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_unboundedDecisionUnaryK_toTuple

/-- `UnboundedDecisionInstance.target` is polynomial-time under `encUnboundedDecisionUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_unboundedDecisionUnaryK_target :
    ComputableInPolyTime UnboundedDecisionInstance.target encUnboundedDecisionUnaryK encNat :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_unboundedDecisionUnaryK_toTuple

private theorem computableInPolyTime_decision_toTuple :
    ComputableInPolyTime (fun x : DecisionInstance ↦ (x.inst, x.target))
      encDecisionInstance (encPair encActiveTimeInstance encNat) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_activeTime_toTuple :
    ComputableInPolyTime (fun x : ActiveTimeInstance ↦ (x.jobs, (x.budget, x.capacity)))
      encActiveTimeInstance (encPair (encList encJob) (encPair encNat encNat)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_decisionUnaryK_toTuple :
    ComputableInPolyTime (fun x : DecisionInstance ↦ (x.inst, x.target))
      encDecisionInstanceUnaryK (encPair encActiveTimeInstanceUnaryK encNat) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_activeTimeUnaryK_toTuple :
    ComputableInPolyTime (fun x : ActiveTimeInstance ↦ (x.jobs, (x.budget, x.capacity)))
      encActiveTimeInstanceUnaryK (encPair (encList encJob) (encPair encUnary encNat)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- `DecisionInstance.inst` is polynomial-time under `encDecisionInstance`. -/
@[fun_prop]
theorem computableInPolyTime_decision_inst :
    ComputableInPolyTime DecisionInstance.inst encDecisionInstance encActiveTimeInstance :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_decision_toTuple

/-- `DecisionInstance.target` is polynomial-time under `encDecisionInstance`. -/
@[fun_prop]
theorem computableInPolyTime_decision_target :
    ComputableInPolyTime DecisionInstance.target encDecisionInstance encNat :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_decision_toTuple

/-- `ActiveTimeInstance.jobs` is polynomial-time under `encActiveTimeInstance`. -/
@[fun_prop]
theorem computableInPolyTime_activeTime_jobs :
    ComputableInPolyTime ActiveTimeInstance.jobs encActiveTimeInstance (encList encJob) :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_activeTime_toTuple

/-- `ActiveTimeInstance.budget` is polynomial-time under `encActiveTimeInstance`. -/
@[fun_prop]
theorem computableInPolyTime_activeTime_budget :
    ComputableInPolyTime ActiveTimeInstance.budget encActiveTimeInstance encNat :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_activeTime_toTuple

/-- `ActiveTimeInstance.capacity` is polynomial-time under `encActiveTimeInstance`. -/
@[fun_prop]
theorem computableInPolyTime_activeTime_capacity :
    ComputableInPolyTime ActiveTimeInstance.capacity encActiveTimeInstance encNat :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_activeTime_toTuple

/-- `DecisionInstance.inst` is polynomial-time under `encDecisionInstanceUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_decisionUnaryK_inst :
    ComputableInPolyTime DecisionInstance.inst encDecisionInstanceUnaryK
      encActiveTimeInstanceUnaryK :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_decisionUnaryK_toTuple

/-- `DecisionInstance.target` is polynomial-time under `encDecisionInstanceUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_decisionUnaryK_target :
    ComputableInPolyTime DecisionInstance.target encDecisionInstanceUnaryK encNat :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_decisionUnaryK_toTuple

/-- `ActiveTimeInstance.jobs` is polynomial-time under `encActiveTimeInstanceUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_activeTimeUnaryK_jobs :
    ComputableInPolyTime ActiveTimeInstance.jobs encActiveTimeInstanceUnaryK (encList encJob) :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_activeTimeUnaryK_toTuple

/-- `ActiveTimeInstance.budget` is polynomial-time under `encActiveTimeInstanceUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_activeTimeUnaryK_budget :
    ComputableInPolyTime ActiveTimeInstance.budget encActiveTimeInstanceUnaryK encUnary :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_activeTimeUnaryK_toTuple

/-- `ActiveTimeInstance.capacity` is polynomial-time under `encActiveTimeInstanceUnaryK`. -/
@[fun_prop]
theorem computableInPolyTime_activeTimeUnaryK_capacity :
    ComputableInPolyTime ActiveTimeInstance.capacity encActiveTimeInstanceUnaryK encNat :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_activeTimeUnaryK_toTuple

/-- `ActiveTimeInstance.mk` is polynomial-time under `encActiveTimeInstance`. -/
theorem computableInPolyTime_activeTime_mk {α : Type} {encIn : α ↪ List Bool}
    {jobs : α → List Job} {budget capacity : α → ℕ}
    (hj : ComputableInPolyTime jobs encIn (encList encJob))
    (hb : ComputableInPolyTime budget encIn encNat)
    (hc : ComputableInPolyTime capacity encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨jobs a, budget a, capacity a⟩ : ActiveTimeInstance))
      encIn encActiveTimeInstance :=
  (hj.prod (hb.prod hc)).of_enc_eq fun _ ↦ rfl

/-- `ActiveTimeInstance.mk` is polynomial-time under `encActiveTimeInstanceUnaryK`. -/
theorem computableInPolyTime_activeTimeUnaryK_mk {α : Type} {encIn : α ↪ List Bool}
    {jobs : α → List Job} {budget capacity : α → ℕ}
    (hj : ComputableInPolyTime jobs encIn (encList encJob))
    (hb : ComputableInPolyTime budget encIn encUnary)
    (hc : ComputableInPolyTime capacity encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨jobs a, budget a, capacity a⟩ : ActiveTimeInstance))
      encIn encActiveTimeInstanceUnaryK :=
  (hj.prod (hb.prod hc)).of_enc_eq fun _ ↦ rfl

/-- `DecisionInstance.mk` is polynomial-time under `encDecisionInstance`. -/
theorem computableInPolyTime_decision_mk {α : Type} {encIn : α ↪ List Bool}
    {inst : α → ActiveTimeInstance} {target : α → ℕ}
    (hi : ComputableInPolyTime inst encIn encActiveTimeInstance)
    (ht : ComputableInPolyTime target encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨inst a, target a⟩ : DecisionInstance))
      encIn encDecisionInstance :=
  (hi.prod ht).of_enc_eq fun _ ↦ rfl

/-- `DecisionInstance.mk` is polynomial-time under `encDecisionInstanceUnaryK`. -/
theorem computableInPolyTime_decisionUnaryK_mk {α : Type} {encIn : α ↪ List Bool}
    {inst : α → ActiveTimeInstance} {target : α → ℕ}
    (hi : ComputableInPolyTime inst encIn encActiveTimeInstanceUnaryK)
    (ht : ComputableInPolyTime target encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨inst a, target a⟩ : DecisionInstance))
      encIn encDecisionInstanceUnaryK :=
  (hi.prod ht).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2608_29418
