module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederick Tang, Fareed Sheriff, Andrew
   Wang, "Online variable-weight scheduling with preempting on jobs with linear and exponential
   penalties", arXiv:2301.10377, https://arxiv.org/abs/2301.10377. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Online Preemptive Scheduling with Linear and Exponential Penalties

This module defines the discrete-time single-machine preemptive scheduling framework for
`arXiv:2301.10377` (*Online variable-weight scheduling with preempting on jobs with linear
and exponential penalties*, Frederick Tang, Fareed Sheriff, Andrew Wang).

## Main definitions

* `LinearJob` and `ExpJob`: linear-penalty and exponential-penalty jobs with release times,
  positive integer processing times, and positive weights / starting penalties.
* `Schedule`: discrete-time single-machine schedule assigning at most one job per unit slot.
* `workDone`, `remainingTime`, `IsActive`, `IsValidSchedule`, `completionTime`: basic
  schedule semantics and validity predicates.
* `expCurrentPenalty`, `expPotential`, `expJobPenalty`, `linJobPenalty`, `expTotalCost`,
  `linTotalCost`, `mixedTotalCost`: penalties, potentials, and flow-time objectives.
* `IsHPF`, `IsHWF`, `IsNaive`, `IsThresholdAlg`, `IsExpFirstAlg`: scheduling policies
  analyzed in Sections 3–4 of `arXiv:2301.10377`, together with constructive greedy
  schedule builders proving every finite instance admits a valid policy schedule.
-/

public section

namespace Papers.arxiv_2301_10377

/-- A job with a linear flow-time penalty `weight * (C - release)`. -/
@[ext]
structure LinearJob where
  /-- Release time of the job. -/
  release : ℕ
  /-- Total integer processing time of the job. -/
  procTime : ℕ
  /-- Positive linear penalty weight `w_i`. -/
  weight : ℝ
  /-- Every job has positive processing time. -/
  procTime_pos : 0 < procTime
  /-- Every linear job has positive weight. -/
  weight_pos : 0 < weight

/-- A job with an exponential flow-time penalty `startPenalty * x ^ (C - release)`. -/
@[ext]
structure ExpJob where
  /-- Release time of the job. -/
  release : ℕ
  /-- Total integer processing time of the job. -/
  procTime : ℕ
  /-- Positive starting penalty `s_i`. -/
  startPenalty : ℝ
  /-- Every job has positive processing time. -/
  procTime_pos : 0 < procTime
  /-- Every exponential job has positive starting penalty. -/
  startPenalty_pos : 0 < startPenalty

/-- A discrete-time single-machine preemptive schedule assigns at most one job to each unit
time slot `[t, t + 1)`. -/
abbrev Schedule (ι : Type*) := ℕ → Option ι

section ScheduleBasics

variable {ι : Type*}

/-- Number of unit timesteps in `[0, t)` during which schedule `S` processes job `i`. -/
noncomputable def workDone (S : Schedule ι) (i : ι) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range t).filter (fun τ ↦ S τ = some i)).card

/-- Remaining processing time of job `i` at time `t` under schedule `S`. -/
noncomputable def remainingTime (p : ι → ℕ) (S : Schedule ι) (i : ι) (t : ℕ) : ℕ :=
  p i - workDone S i t

/-- Job `i` is active (released and unfinished) at timestep `t` under schedule `S`. -/
def IsActive (r p : ι → ℕ) (S : Schedule ι) (i : ι) (t : ℕ) : Prop :=
  r i ≤ t ∧ workDone S i t < p i

/-- A schedule `S` is valid for jobs `(r, p)` if there is a finite horizon `H` after which
the machine is idle, every job is only processed at or after its release time, and every
job receives exactly `p i` units of processing by horizon `H`. -/
def IsValidSchedule (r p : ι → ℕ) (S : Schedule ι) : Prop :=
  ∃ H : ℕ,
    (∀ t, H ≤ t → S t = none) ∧
    (∀ t i, S t = some i → r i ≤ t) ∧
    (∀ i, workDone S i H = p i)

/-- Completion time `C_i` of job `i` in schedule `S`, defined as `1 + max {t | S t = some i}`
when job `i` is scheduled at least once, and `0` otherwise. -/
noncomputable def completionTime (S : Schedule ι) (i : ι) : ℕ := by
  classical
  exact if h : ∃ H : ℕ, (∀ t, H ≤ t → S t = none) ∧ ∃ t < H, S t = some i then
    let H := Classical.choose h
    let s := (Finset.range H).filter (fun τ ↦ S τ = some i)
    have hs : s.Nonempty := by
      rcases (Classical.choose_spec h).2 with ⟨t, htH, hSt⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htH, hSt⟩⟩
    s.max' hs + 1
  else 0

/-- Characterization of `workDone` as the cardinality of matching slots in `Finset.range t`. -/
theorem workDone_eq_card_filter (S : Schedule ι) (i : ι) (t : ℕ) :
    workDone S i t =
      (by classical exact ((Finset.range t).filter (fun τ ↦ S τ = some i)).card) := by
  rfl

/-- `workDone S i t` equals `A.card` when `A` characterizes `{τ < t | S τ = some i}`. -/
theorem workDone_eq_card_of_mem_iff (S : Schedule ι) (i : ι) (t : ℕ) (A : Finset ℕ)
    (h : ∀ τ, τ ∈ A ↔ τ < t ∧ S τ = some i) :
    workDone S i t = A.card := by
  classical
  unfold workDone
  congr 1
  ext τ
  simp only [Finset.mem_filter, Finset.mem_range, h]

/-- Characterization of `remainingTime`. -/
theorem remainingTime_eq (p : ι → ℕ) (S : Schedule ι) (i : ι) (t : ℕ) :
    remainingTime p S i t = p i - workDone S i t := by
  rfl

/-- Characterization of `IsActive`. -/
theorem isActive_iff (r p : ι → ℕ) (S : Schedule ι) (i : ι) (t : ℕ) :
    IsActive r p S i t ↔ r i ≤ t ∧ workDone S i t < p i := by
  rfl

/-- Characterization of `IsValidSchedule`. -/
theorem isValidSchedule_iff (r p : ι → ℕ) (S : Schedule ι) :
    IsValidSchedule r p S ↔
      ∃ H : ℕ,
        (∀ t, H ≤ t → S t = none) ∧
        (∀ t i, S t = some i → r i ≤ t) ∧
        (∀ i, workDone S i H = p i) := by
  rfl

@[simp]
theorem workDone_zero (S : Schedule ι) (i : ι) : workDone S i 0 = 0 := by
  classical
  simp [workDone]

/-- One-step recurrence for `workDone`. -/
theorem workDone_succ (S : Schedule ι) (i : ι) (t : ℕ) :
    workDone S i (t + 1) = workDone S i t + (by classical exact if S t = some i then 1 else 0) := by
  classical
  simp only [workDone, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

/-- `workDone S i (t + 1) = workDone S i t + 1` when `S t = some i`. -/
theorem workDone_succ_eq_self (S : Schedule ι) {i : ι} {t : ℕ} (h : S t = some i) :
    workDone S i (t + 1) = workDone S i t + 1 := by
  classical
  rw [workDone_succ]
  simp [h]

/-- `workDone S i (t + 1) = workDone S i t` when `S t ≠ some i`. -/
theorem workDone_succ_of_ne (S : Schedule ι) {i : ι} {t : ℕ} (h : S t ≠ some i) :
    workDone S i (t + 1) = workDone S i t := by
  classical
  rw [workDone_succ]
  simp [h]

/-- `workDone S i` is monotone in time. -/
@[gcongr]
theorem workDone_mono (S : Schedule ι) (i : ι) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    workDone S i t₁ ≤ workDone S i t₂ := by
  classical
  unfold workDone
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- `workDone S i t` is bounded by `t`. -/
theorem workDone_le_time (S : Schedule ι) (i : ι) (t : ℕ) : workDone S i t ≤ t := by
  classical
  unfold workDone
  calc ((Finset.range t).filter (fun τ ↦ S τ = some i)).card
      ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

/-- If `S` is idle from `H` onwards, then `workDone` is constant from `H` onwards. -/
theorem workDone_eq_of_idle_ge {S : Schedule ι} {H : ℕ}
    (hidle : ∀ t, H ≤ t → S t = none) (i : ι) {t : ℕ} (ht : H ≤ t) :
    workDone S i t = workDone S i H := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hnone : S k ≠ some i := by
      rw [hidle k hk]
      simp
    rw [workDone_succ_of_ne S hnone, ih]

/-- In a valid schedule, `workDone S i t ≤ p i` at all times `t`. -/
theorem workDone_le_procTime {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) (i : ι) (t : ℕ) : workDone S i t ≤ p i := by
  rcases hS with ⟨H, hidle, _, hdone⟩
  rcases le_total t H with ht | ht
  · exact (workDone_mono S i ht).trans (le_of_eq (hdone i))
  · rw [workDone_eq_of_idle_ge hidle i ht, hdone i]

/-- If `S` respects release times, `workDone S i t = 0` for `t ≤ r i`. -/
theorem workDone_eq_zero_of_le_release {r : ι → ℕ} {S : Schedule ι}
    (hrel : ∀ t i, S t = some i → r i ≤ t) (i : ι) {t : ℕ} (ht : t ≤ r i) :
    workDone S i t = 0 := by
  classical
  unfold workDone
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ hτ hSτ
  have h1 : τ < t := Finset.mem_range.mp hτ
  have h2 : r i ≤ τ := hrel τ i hSτ
  omega

/-- If `S` respects release times, `workDone S i t ≤ t - r i` at all times `t`. -/
theorem workDone_le_sub_release {r : ι → ℕ} {S : Schedule ι}
    (hrel : ∀ t i, S t = some i → r i ≤ t) (i : ι) (t : ℕ) :
    workDone S i t ≤ t - r i := by
  classical
  unfold workDone
  have hsub : (Finset.range t).filter (fun τ ↦ S τ = some i) ⊆ Finset.Ico (r i) t := by
    intro τ hτ
    rcases Finset.mem_filter.mp hτ with ⟨hτt, hSτ⟩
    exact Finset.mem_Ico.mpr ⟨hrel τ i hSτ, Finset.mem_range.mp hτt⟩
  calc ((Finset.range t).filter (fun τ ↦ S τ = some i)).card
      ≤ (Finset.Ico (r i) t).card := Finset.card_le_card hsub
    _ = t - r i := Nat.card_Ico _ _

/-- Total work done across all jobs in a finite type up to time `t` equals the number of
busy timesteps in `[0, t)`. -/
theorem sum_workDone_eq_busy_card [Fintype ι] (S : Schedule ι) (t : ℕ) :
    ∑ i : ι, workDone S i t = ((Finset.range t).filter (fun τ ↦ (S τ).isSome)).card := by
  classical
  induction t with
  | zero => simp
  | succ k ih =>
    simp only [workDone_succ, Finset.sum_add_distrib, ih, Finset.range_add_one,
      Finset.filter_insert]
    cases hSk : S k with
    | none =>
      simp
    | some j =>
      simp only [Option.isSome_some, ↓reduceIte, Finset.card_insert_of_notMem,
        Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and, not_false_eq_true]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj

/-- Total work done across all jobs in a finite type up to time `t` is at most `t`. -/
theorem sum_workDone_le_time [Fintype ι] (S : Schedule ι) (t : ℕ) :
    ∑ i : ι, workDone S i t ≤ t := by
  classical
  rw [sum_workDone_eq_busy_card]
  calc ((Finset.range t).filter (fun τ ↦ (S τ).isSome)).card
      ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

/-- Total work done across a subset `U` of jobs during `[t₁, t₂)` is at most `t₂ - t₁`. -/
theorem sum_workDone_sub_le (S : Schedule ι) (U : Finset ι) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    ∑ i ∈ U, (workDone S i t₂ - workDone S i t₁) ≤ t₂ - t₁ := by
  classical
  have hstep : ∀ i : ι, workDone S i t₂ - workDone S i t₁ =
      ((Finset.Ico t₁ t₂).filter (fun τ ↦ S τ = some i)).card := by
    intro i
    have hdisj : Disjoint ((Finset.range t₁).filter (fun τ ↦ S τ = some i))
        ((Finset.Ico t₁ t₂).filter (fun τ ↦ S τ = some i)) := by
      rw [Finset.disjoint_left]
      intro τ h1 h2
      have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hunion : (Finset.range t₂).filter (fun τ ↦ S τ = some i) =
        (Finset.range t₁).filter (fun τ ↦ S τ = some i) ∪
        (Finset.Ico t₁ t₂).filter (fun τ ↦ S τ = some i) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · intro ⟨hτ, hSτ⟩
        by_cases h1 : τ < t₁
        · exact Or.inl ⟨h1, hSτ⟩
        · exact Or.inr ⟨⟨Nat.le_of_not_lt h1, hτ⟩, hSτ⟩
      · rintro (⟨h1, hSτ⟩ | ⟨⟨_, h2⟩, hSτ⟩)
        · exact ⟨lt_of_lt_of_le h1 h, hSτ⟩
        · exact ⟨h2, hSτ⟩
    have hcard : workDone S i t₂ = workDone S i t₁ +
        ((Finset.Ico t₁ t₂).filter (fun τ ↦ S τ = some i)).card := by
      unfold workDone
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    omega
  simp_rw [hstep]
  have hbi : ∑ i ∈ U, ((Finset.Ico t₁ t₂).filter (fun τ ↦ S τ = some i)).card =
      ((Finset.Ico t₁ t₂).filter (fun τ ↦ ∃ i ∈ U, S τ = some i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext τ
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨i, hiU, hτ, hSτ⟩
        exact ⟨hτ, i, hiU, hSτ⟩
      · rintro ⟨hτ, i, hiU, hSτ⟩
        exact ⟨i, hiU, hτ, hSτ⟩
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro τ h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2
      exact hij (Option.some.inj e2)
  rw [hbi]
  calc ((Finset.Ico t₁ t₂).filter (fun τ ↦ ∃ i ∈ U, S τ = some i)).card
      ≤ (Finset.Ico t₁ t₂).card := Finset.card_filter_le _ _
    _ = t₂ - t₁ := Nat.card_Ico t₁ t₂

/-- If `S` is valid and `0 < p i`, then `S` processes job `i` at least once before its horizon. -/
theorem exists_slot_of_valid {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) :
    ∃ H : ℕ, (∀ t, H ≤ t → S t = none) ∧ ∃ t < H, S t = some i := by
  classical
  rcases hS with ⟨H, hidle, _, hdone⟩
  refine ⟨H, hidle, ?_⟩
  have hcard : ((Finset.range H).filter (fun τ ↦ S τ = some i)).card = p i := hdone i
  have hpos : 0 < ((Finset.range H).filter (fun τ ↦ S τ = some i)).card := by
    rw [hcard]
    exact hp
  rcases Finset.card_pos.mp hpos with ⟨t, ht⟩
  rcases Finset.mem_filter.mp ht with ⟨htH, hSt⟩
  exact ⟨t, Finset.mem_range.mp htH, hSt⟩

/-- Characterization of `completionTime` in a valid schedule: `completionTime S i = t + 1`
for the last slot `t` processing `i`. -/
theorem completionTime_spec {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) :
    0 < completionTime S i ∧
    S (completionTime S i - 1) = some i ∧
    (∀ t, completionTime S i ≤ t → S t ≠ some i) := by
  classical
  have hex := exists_slot_of_valid hS hp
  unfold completionTime
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    exact (Finset.mem_filter.mp (Finset.max'_mem
      ((Finset.range (Classical.choose hex)).filter (fun τ ↦ S τ = some i)) _)).2
  · intro t ht hSt
    by_cases htH : t < Classical.choose hex
    · have hle := Finset.le_max'
        ((Finset.range (Classical.choose hex)).filter (fun τ ↦ S τ = some i)) t
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htH, hSt⟩)
      omega
    · have hnone := (Classical.choose_spec hex).1 t (Nat.le_of_not_lt htH)
      rw [hnone] at hSt
      simp at hSt

/-- Every slot processing job `i` occurs strictly before `completionTime S i`. -/
theorem lt_completionTime_of_slot {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) {t : ℕ} (hSt : S t = some i) :
    t < completionTime S i := by
  by_contra hle
  exact (completionTime_spec hS hp).2.2 t (Nat.le_of_not_lt hle) hSt

/-- At time `t ≥ completionTime S i`, job `i` has received all `p i` units of work. -/
theorem workDone_eq_procTime_of_ge_completionTime {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) {t : ℕ} (ht : completionTime S i ≤ t) :
    workDone S i t = p i := by
  classical
  rcases hS with ⟨H, hidle, hrel, hdone⟩
  have hS' : IsValidSchedule r p S := ⟨H, hidle, hrel, hdone⟩
  have hsub : (Finset.range H).filter (fun τ ↦ S τ = some i) =
      (Finset.range t).filter (fun τ ↦ S τ = some i) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨_, hSτ⟩
      have hlt := lt_completionTime_of_slot hS' hp hSτ
      exact ⟨lt_of_lt_of_le hlt ht, hSτ⟩
    · intro ⟨_, hSτ⟩
      refine ⟨?_, hSτ⟩
      by_contra hge
      have hnone := hidle τ (Nat.le_of_not_lt hge)
      rw [hnone] at hSτ
      simp at hSτ
  have hEq : workDone S i t = workDone S i H := by
    unfold workDone
    rw [hsub]
  rw [hEq, hdone i]

/-- A job is unfinished at time `t` iff `t < completionTime S i`. -/
theorem workDone_lt_procTime_iff {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) (t : ℕ) :
    workDone S i t < p i ↔ t < completionTime S i := by
  constructor
  · intro hlt
    by_contra hge
    have heq := workDone_eq_procTime_of_ge_completionTime hS hp (Nat.le_of_not_lt hge)
    omega
  · intro hlt
    have hspec := completionTime_spec hS hp
    have hlast : t ≤ completionTime S i - 1 := by omega
    have h1 : workDone S i t ≤ workDone S i (completionTime S i - 1) := workDone_mono S i hlast
    have h2 : workDone S i (completionTime S i - 1) + 1 = workDone S i (completionTime S i) := by
      rw [← workDone_succ_eq_self S hspec.2.1, Nat.sub_add_cancel hspec.1]
    have h3 : workDone S i (completionTime S i) = p i :=
      workDone_eq_procTime_of_ge_completionTime hS hp le_rfl
    omega

/-- In a valid schedule, `r i + p i ≤ completionTime S i`. -/
theorem release_add_procTime_le_completionTime {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) :
    r i + p i ≤ completionTime S i := by
  rcases hS with ⟨H, hidle, hrel, hdone⟩
  have hS' : IsValidSchedule r p S := ⟨H, hidle, hrel, hdone⟩
  have hdone_c := workDone_eq_procTime_of_ge_completionTime hS' hp le_rfl
  have hle := workDone_le_sub_release hrel i (completionTime S i)
  have hlast := (completionTime_spec hS' hp).2.1
  have hpos := (completionTime_spec hS' hp).1
  have hrc : r i ≤ completionTime S i - 1 := hrel _ _ hlast
  omega

/-- In a valid schedule, `r i ≤ completionTime S i`. -/
theorem release_le_completionTime {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) :
    r i ≤ completionTime S i :=
  le_trans (Nat.le_add_right _ _) (release_add_procTime_le_completionTime hS hp)

/-- Job `i` is active at time `t` iff `r i ≤ t ∧ t < completionTime S i`. -/
theorem isActive_iff_mem_Ico {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) (t : ℕ) :
    IsActive r p S i t ↔ r i ≤ t ∧ t < completionTime S i := by
  unfold IsActive
  rw [workDone_lt_procTime_iff hS hp]

/-- Number of timesteps in `[0, H)` when job `i` is active equals its flow time
`completionTime S i - r i`, provided `completionTime S i ≤ H`. -/
theorem active_card_eq_flowTime {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) {H : ℕ}
    (hH : completionTime S i ≤ H) :
    (by classical exact ((Finset.range H).filter (fun t ↦ IsActive r p S i t)).card) =
      completionTime S i - r i := by
  classical
  have heq : (Finset.range H).filter (fun t ↦ IsActive r p S i t) =
      Finset.Ico (r i) (completionTime S i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, isActive_iff_mem_Ico hS hp]
    constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨lt_of_lt_of_le h.2 hH, h⟩
  rw [heq, Nat.card_Ico]

/-- A job completes at `t + 1` iff `S t = some i` and `workDone S i t + 1 = p i`. -/
theorem completionTime_eq_succ_iff {r p : ι → ℕ} {S : Schedule ι}
    (hS : IsValidSchedule r p S) {i : ι} (hp : 0 < p i) (t : ℕ) :
    completionTime S i = t + 1 ↔ S t = some i ∧ workDone S i t + 1 = p i := by
  constructor
  · intro hc
    have hspec := completionTime_spec hS hp
    rw [hc, Nat.add_sub_cancel] at hspec
    refine ⟨hspec.2.1, ?_⟩
    have h1 := workDone_eq_procTime_of_ge_completionTime hS hp (le_of_eq hc)
    rw [workDone_succ_eq_self S hspec.2.1] at h1
    exact h1
  · rintro ⟨hSt, hw⟩
    have h1 : t < completionTime S i := lt_completionTime_of_slot hS hp hSt
    have h2 : workDone S i (t + 1) = p i := by
      rw [workDone_succ_eq_self S hSt, hw]
    have h3 : ¬ (t + 1 < completionTime S i) := by
      rw [← workDone_lt_procTime_iff hS hp, h2]
      exact lt_irrefl _
    omega

end ScheduleBasics

section PenaltiesAndCosts

/-- Current penalty `s'_i(t) = s_i * x ^ (t - r_i)` of exponential job `job` at time `t`. -/
noncomputable def expCurrentPenalty (x : ℝ) (job : ExpJob) (t : ℕ) : ℝ :=
  job.startPenalty * x ^ ((t : ℤ) - (job.release : ℤ))

/-- Potential `s'_i(t) * x ^ t_i = s_i * x ^ (t - r_i + (p_i - wDone))` of exponential job `job`
at time `t` when `wDone` units of it have been processed. -/
noncomputable def expPotential (x : ℝ) (job : ExpJob) (wDone t : ℕ) : ℝ :=
  job.startPenalty * x ^ ((t : ℤ) - (job.release : ℤ) + ((job.procTime : ℤ) - (wDone : ℤ)))

/-- Final exponential flow-time penalty `s_i * x ^ (c - r_i)` for completion time `c`. -/
noncomputable def expJobPenalty (x : ℝ) (job : ExpJob) (c : ℕ) : ℝ :=
  job.startPenalty * x ^ ((c : ℤ) - (job.release : ℤ))

/-- Final linear flow-time penalty `w_i * (c - r_i)` for completion time `c`. -/
def linJobPenalty (job : LinearJob) (c : ℕ) : ℝ :=
  job.weight * ((c - job.release : ℕ) : ℝ)

/-- Total exponential flow-time penalty of schedule `S` on exponential jobs `jobs`. -/
noncomputable def expTotalCost {ιE : Type*} [Fintype ιE]
    (x : ℝ) (jobs : ιE → ExpJob) (S : Schedule ιE) : ℝ :=
  ∑ i : ιE, expJobPenalty x (jobs i) (completionTime S i)

/-- Total linear flow-time penalty of schedule `S` on linear jobs `jobs`. -/
noncomputable def linTotalCost {ιL : Type*} [Fintype ιL]
    (jobs : ιL → LinearJob) (S : Schedule ιL) : ℝ :=
  ∑ i : ιL, linJobPenalty (jobs i) (completionTime S i)

/-- Restrict a mixed schedule on `ιL ⊕ ιE` to its linear-job slots. -/
def restrictLin {ιL ιE : Type*} (S : Schedule (ιL ⊕ ιE)) : Schedule ιL :=
  fun t ↦ match S t with
    | some (Sum.inl l) => some l
    | _ => none

/-- Restrict a mixed schedule on `ιL ⊕ ιE` to its exponential-job slots. -/
def restrictExp {ιL ιE : Type*} (S : Schedule (ιL ⊕ ιE)) : Schedule ιE :=
  fun t ↦ match S t with
    | some (Sum.inr e) => some e
    | _ => none

/-- Release time of a job in a mixed linear/exponential instance. -/
def mixedRelease {ιL ιE : Type*} (lin : ιL → LinearJob) (exp : ιE → ExpJob) :
    ιL ⊕ ιE → ℕ :=
  Sum.elim (fun l ↦ (lin l).release) (fun e ↦ (exp e).release)

/-- Processing time of a job in a mixed linear/exponential instance. -/
def mixedProcTime {ιL ιE : Type*} (lin : ιL → LinearJob) (exp : ιE → ExpJob) :
    ιL ⊕ ιE → ℕ :=
  Sum.elim (fun l ↦ (lin l).procTime) (fun e ↦ (exp e).procTime)

/-- Total flow-time penalty of a mixed schedule `S` on linear jobs `lin` and exponential jobs
`exp` with base `x`. -/
noncomputable def mixedTotalCost {ιL ιE : Type*} [Fintype ιL] [Fintype ιE]
    (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob) (S : Schedule (ιL ⊕ ιE)) : ℝ :=
  linTotalCost lin (restrictLin S) + expTotalCost x exp (restrictExp S)

/-- Maximum linear penalty weight `M = max_{l} w_l` over a nonempty finite set of linear jobs. -/
noncomputable def maxLinWeight {ιL : Type*} [Fintype ιL] [Nonempty ιL]
    (lin : ιL → LinearJob) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun l ↦ (lin l).weight)

/-- Minimum exponential starting penalty `s_min = min_{e} s_e` over a nonempty finite set of
exponential jobs. -/
noncomputable def minStartPenalty {ιE : Type*} [Fintype ιE] [Nonempty ιE]
    (exp : ιE → ExpJob) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun e ↦ (exp e).startPenalty)

/-- Evaluation of `linJobPenalty`. -/
theorem linJobPenalty_eq (job : LinearJob) (c : ℕ) :
    linJobPenalty job c = job.weight * ((c - job.release : ℕ) : ℝ) := by
  rfl

/-- Evaluation of `expTotalCost` as a finite sum. -/
theorem expTotalCost_eq_sum {ιE : Type*} [Fintype ιE]
    (x : ℝ) (jobs : ιE → ExpJob) (S : Schedule ιE) :
    expTotalCost x jobs S = ∑ i : ιE, expJobPenalty x (jobs i) (completionTime S i) := by
  rfl

/-- Evaluation of `linTotalCost` as a finite sum. -/
theorem linTotalCost_eq_sum {ιL : Type*} [Fintype ιL]
    (jobs : ιL → LinearJob) (S : Schedule ιL) :
    linTotalCost jobs S = ∑ i : ιL, linJobPenalty (jobs i) (completionTime S i) := by
  rfl

/-- Evaluation of `mixedTotalCost` as the sum of linear and exponential costs. -/
theorem mixedTotalCost_eq {ιL ιE : Type*} [Fintype ιL] [Fintype ιE]
    (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob) (S : Schedule (ιL ⊕ ιE)) :
    mixedTotalCost x lin exp S =
      linTotalCost lin (restrictLin S) + expTotalCost x exp (restrictExp S) := by
  rfl

/-- Evaluation of `expPotential`. -/
theorem expPotential_eq (x : ℝ) (job : ExpJob) (wDone t : ℕ) :
    expPotential x job wDone t =
      job.startPenalty *
        x ^ ((t : ℤ) - (job.release : ℤ) + ((job.procTime : ℤ) - (wDone : ℤ))) := by
  rfl

/-- Evaluation of `expJobPenalty`. -/
theorem expJobPenalty_eq (x : ℝ) (job : ExpJob) (c : ℕ) :
    expJobPenalty x job c = job.startPenalty * x ^ ((c : ℤ) - (job.release : ℤ)) := by
  rfl

/-- Evaluation of `expCurrentPenalty`. -/
theorem expCurrentPenalty_eq (x : ℝ) (job : ExpJob) (t : ℕ) :
    expCurrentPenalty x job t = job.startPenalty * x ^ ((t : ℤ) - (job.release : ℤ)) := by
  rfl

@[simp]
theorem mixedRelease_inl {ιL ιE : Type*} (lin : ιL → LinearJob) (exp : ιE → ExpJob) (l : ιL) :
    mixedRelease lin exp (Sum.inl l) = (lin l).release := by
  rfl

@[simp]
theorem mixedRelease_inr {ιL ιE : Type*} (lin : ιL → LinearJob) (exp : ιE → ExpJob) (e : ιE) :
    mixedRelease lin exp (Sum.inr e) = (exp e).release := by
  rfl

@[simp]
theorem mixedProcTime_inl {ιL ιE : Type*} (lin : ιL → LinearJob) (exp : ιE → ExpJob) (l : ιL) :
    mixedProcTime lin exp (Sum.inl l) = (lin l).procTime := by
  rfl

@[simp]
theorem mixedProcTime_inr {ιL ιE : Type*} (lin : ιL → LinearJob) (exp : ιE → ExpJob) (e : ιE) :
    mixedProcTime lin exp (Sum.inr e) = (exp e).procTime := by
  rfl

/-- Value of `restrictLin S t` when `S t = some (Sum.inl l)`. -/
theorem restrictLin_eq_some_of_inl {ιL ιE : Type*} {S : Schedule (ιL ⊕ ιE)} {t : ℕ} {l : ιL}
    (h : S t = some (Sum.inl l)) : restrictLin S t = some l := by
  simp [restrictLin, h]

/-- Value of `restrictLin S t` when `S t = some (Sum.inr e)`. -/
theorem restrictLin_eq_none_of_inr {ιL ιE : Type*} {S : Schedule (ιL ⊕ ιE)} {t : ℕ} {e : ιE}
    (h : S t = some (Sum.inr e)) : restrictLin S t = none := by
  simp [restrictLin, h]

/-- Value of `restrictLin S t` when `S t = none`. -/
theorem restrictLin_eq_none_of_none {ιL ιE : Type*} {S : Schedule (ιL ⊕ ιE)} {t : ℕ}
    (h : S t = none) : restrictLin S t = none := by
  simp [restrictLin, h]

/-- Value of `restrictExp S t` when `S t = some (Sum.inr e)`. -/
theorem restrictExp_eq_some_of_inr {ιL ιE : Type*} {S : Schedule (ιL ⊕ ιE)} {t : ℕ} {e : ιE}
    (h : S t = some (Sum.inr e)) : restrictExp S t = some e := by
  simp [restrictExp, h]

/-- Value of `restrictExp S t` when `S t = some (Sum.inl l)`. -/
theorem restrictExp_eq_none_of_inl {ιL ιE : Type*} {S : Schedule (ιL ⊕ ιE)} {t : ℕ} {l : ιL}
    (h : S t = some (Sum.inl l)) : restrictExp S t = none := by
  simp [restrictExp, h]

/-- Value of `restrictExp S t` when `S t = none`. -/
theorem restrictExp_eq_none_of_none {ιL ιE : Type*} {S : Schedule (ιL ⊕ ιE)} {t : ℕ}
    (h : S t = none) : restrictExp S t = none := by
  simp [restrictExp, h]

/-- `restrictLin S t = some l` iff `S t = some (Sum.inl l)`. -/
theorem restrictLin_eq_some_iff {ιL ιE : Type*} (S : Schedule (ιL ⊕ ιE)) (t : ℕ) (l : ιL) :
    restrictLin S t = some l ↔ S t = some (Sum.inl l) := by
  unfold restrictLin
  cases S t with
  | none => simp
  | some x => cases x <;> simp

/-- `restrictExp S t = some e` iff `S t = some (Sum.inr e)`. -/
theorem restrictExp_eq_some_iff {ιL ιE : Type*} (S : Schedule (ιL ⊕ ιE)) (t : ℕ) (e : ιE) :
    restrictExp S t = some e ↔ S t = some (Sum.inr e) := by
  unfold restrictExp
  cases S t with
  | none => simp
  | some x => cases x <;> simp

/-- `expPotential` is positive when `0 < x`. -/
theorem expPotential_pos {x : ℝ} (hx : 0 < x) (job : ExpJob) (wDone t : ℕ) :
    0 < expPotential x job wDone t := by
  unfold expPotential
  have h1 := job.startPenalty_pos
  positivity

/-- `expJobPenalty` is positive when `0 < x`. -/
theorem expJobPenalty_pos {x : ℝ} (hx : 0 < x) (job : ExpJob) (c : ℕ) :
    0 < expJobPenalty x job c := by
  unfold expJobPenalty
  have h1 := job.startPenalty_pos
  positivity

/-- When `job.release ≤ c`, `expJobPenalty x job c = job.startPenalty * x ^ (c - job.release)`. -/
theorem expJobPenalty_eq_pow (x : ℝ) (job : ExpJob) {c : ℕ} (h : job.release ≤ c) :
    expJobPenalty x job c = job.startPenalty * x ^ (c - job.release) := by
  unfold expJobPenalty
  rw [← Int.ofNat_sub h, zpow_natCast]

/-- When `job.release ≤ t`, `expCurrentPenalty x job t = job.startPenalty * x ^ (t - r)`. -/
theorem expCurrentPenalty_eq_pow (x : ℝ) (job : ExpJob) {t : ℕ} (h : job.release ≤ t) :
    expCurrentPenalty x job t = job.startPenalty * x ^ (t - job.release) := by
  unfold expCurrentPenalty
  rw [← Int.ofNat_sub h, zpow_natCast]

/-- When `wDone = job.procTime - 1`, `expPotential x job wDone t = expJobPenalty x job (t + 1)`. -/
theorem expPotential_eq_penalty_at_finish (x : ℝ) (job : ExpJob) {wDone t : ℕ}
    (hw : wDone + 1 = job.procTime) :
    expPotential x job wDone t = expJobPenalty x job (t + 1) := by
  unfold expPotential expJobPenalty
  congr 1
  congr 1
  omega

/-- Processing a job leaves its potential unchanged; waiting multiplies its potential by `x`. -/
theorem expPotential_succ_of_work {x : ℝ} (job : ExpJob) (wDone t : ℕ) :
    expPotential x job (wDone + 1) (t + 1) = expPotential x job wDone t := by
  unfold expPotential
  congr 1
  congr 1
  push_cast
  ring

/-- Waiting one timestep multiplies potential by `x`. -/
theorem expPotential_succ_of_wait {x : ℝ} (hx : x ≠ 0) (job : ExpJob) (wDone t : ℕ) :
    expPotential x job wDone (t + 1) = x * expPotential x job wDone t := by
  unfold expPotential
  have hpow : x ^ (((t + 1 : ℕ) : ℤ) - (job.release : ℤ) + ((job.procTime : ℤ) - (wDone : ℤ))) =
      x ^ ((t : ℤ) - (job.release : ℤ) + ((job.procTime : ℤ) - (wDone : ℤ))) * x := by
    rw [← zpow_add_one₀ hx]
    congr 1
    push_cast
    ring
  rw [hpow]
  ring

/-- `maxLinWeight` is positive. -/
theorem maxLinWeight_pos {ιL : Type*} [Fintype ιL] [Nonempty ιL] (lin : ιL → LinearJob) :
    0 < maxLinWeight lin := by
  obtain ⟨l⟩ := ‹Nonempty ιL›
  exact lt_of_lt_of_le (lin l).weight_pos
    (Finset.le_sup' (fun i ↦ (lin i).weight) (Finset.mem_univ l))

/-- Every linear job weight is at most `maxLinWeight`. -/
theorem weight_le_maxLinWeight {ιL : Type*} [Fintype ιL] [Nonempty ιL]
    (lin : ιL → LinearJob) (l : ιL) :
    (lin l).weight ≤ maxLinWeight lin :=
  Finset.le_sup' (fun i ↦ (lin i).weight) (Finset.mem_univ l)

/-- `maxLinWeight lin ≤ c` iff every linear job has weight at most `c`. -/
theorem maxLinWeight_le_iff {ιL : Type*} [Fintype ιL] [Nonempty ιL]
    (lin : ιL → LinearJob) {c : ℝ} :
    maxLinWeight lin ≤ c ↔ ∀ l : ιL, (lin l).weight ≤ c := by
  unfold maxLinWeight
  simp [Finset.sup'_le_iff]

/-- `minStartPenalty` is positive. -/
theorem minStartPenalty_pos {ιE : Type*} [Fintype ιE] [Nonempty ιE] (exp : ιE → ExpJob) :
    0 < minStartPenalty exp := by
  unfold minStartPenalty
  rw [Finset.lt_inf'_iff]
  intro e _
  exact (exp e).startPenalty_pos

/-- `minStartPenalty` is at most every exponential job's starting penalty. -/
theorem minStartPenalty_le_startPenalty {ιE : Type*} [Fintype ιE] [Nonempty ιE]
    (exp : ιE → ExpJob) (e : ιE) :
    minStartPenalty exp ≤ (exp e).startPenalty :=
  Finset.inf'_le (fun i ↦ (exp i).startPenalty) (Finset.mem_univ e)

/-- `c ≤ minStartPenalty exp` iff `c` is at most every exponential job's starting penalty. -/
theorem le_minStartPenalty_iff {ιE : Type*} [Fintype ιE] [Nonempty ιE]
    (exp : ιE → ExpJob) {c : ℝ} :
    c ≤ minStartPenalty exp ↔ ∀ e : ιE, c ≤ (exp e).startPenalty := by
  unfold minStartPenalty
  simp [Finset.le_inf'_iff]

/-- `workDone` on `restrictLin S` agrees with `workDone` on `S` for `Sum.inl l`. -/
theorem workDone_restrictLin {ιL ιE : Type*} (S : Schedule (ιL ⊕ ιE)) (l : ιL) (t : ℕ) :
    workDone (restrictLin S) l t = workDone S (Sum.inl l) t := by
  classical
  unfold workDone restrictLin
  congr 1
  ext τ
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  cases S τ with
  | none => simp
  | some x => cases x <;> simp

/-- `workDone` on `restrictExp S` agrees with `workDone` on `S` for `Sum.inr e`. -/
theorem workDone_restrictExp {ιL ιE : Type*} (S : Schedule (ιL ⊕ ιE)) (e : ιE) (t : ℕ) :
    workDone (restrictExp S) e t = workDone S (Sum.inr e) t := by
  classical
  unfold workDone restrictExp
  congr 1
  ext τ
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  cases S τ with
  | none => simp
  | some x => cases x <;> simp

/-- Restricting a valid mixed schedule to linear jobs yields a valid linear schedule. -/
theorem isValidSchedule_restrictLin {ιL ιE : Type*}
    {lin : ιL → LinearJob} {exp : ιE → ExpJob} {S : Schedule (ιL ⊕ ιE)}
    (hS : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S) :
    IsValidSchedule (fun l ↦ (lin l).release) (fun l ↦ (lin l).procTime) (restrictLin S) := by
  rcases hS with ⟨H, hidle, hrel, hdone⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t ht
    simp [restrictLin, hidle t ht]
  · intro t l hSl
    unfold restrictLin at hSl
    cases hSt : S t with
    | none => rw [hSt] at hSl; simp at hSl
    | some x =>
      cases x with
      | inl l' =>
        rw [hSt] at hSl
        have hEq : l' = l := Option.some.inj hSl
        subst hEq
        exact hrel t (Sum.inl l') hSt
      | inr e => rw [hSt] at hSl; simp at hSl
  · intro l
    rw [workDone_restrictLin]
    exact hdone (Sum.inl l)

/-- Restricting a valid mixed schedule to exponential jobs yields a valid exponential schedule. -/
theorem isValidSchedule_restrictExp {ιL ιE : Type*}
    {lin : ιL → LinearJob} {exp : ιE → ExpJob} {S : Schedule (ιL ⊕ ιE)}
    (hS : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S) :
    IsValidSchedule (fun e ↦ (exp e).release) (fun e ↦ (exp e).procTime) (restrictExp S) := by
  rcases hS with ⟨H, hidle, hrel, hdone⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t ht
    simp [restrictExp, hidle t ht]
  · intro t e hSe
    unfold restrictExp at hSe
    cases hSt : S t with
    | none => rw [hSt] at hSe; simp at hSe
    | some x =>
      cases x with
      | inl l => rw [hSt] at hSe; simp at hSe
      | inr e' =>
        rw [hSt] at hSe
        have hEq : e' = e := Option.some.inj hSe
        subst hEq
        exact hrel t (Sum.inr e') hSt
  · intro e
    rw [workDone_restrictExp]
    exact hdone (Sum.inr e)

/-- Total active linear weight at timestep `t` under schedule `S`. -/
noncomputable def activeLinWeight {ιL : Type*} [Fintype ιL]
    (jobs : ιL → LinearJob) (S : Schedule ιL) (t : ℕ) : ℝ := by
  classical
  exact ∑ i : ιL,
    if IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t
    then (jobs i).weight else 0

/-- Evaluation of `activeLinWeight`. -/
theorem activeLinWeight_eq_sum {ιL : Type*} [Fintype ιL]
    (jobs : ιL → LinearJob) (S : Schedule ιL) (t : ℕ) :
    activeLinWeight jobs S t =
      ∑ i : ιL, by
        classical
        exact if IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t
          then (jobs i).weight else 0 := by
  rfl

/-- Total linear flow-time cost equals the sum over all timesteps of the weights of active
linear jobs. -/
theorem linTotalCost_eq_sum_active_weight {ιL : Type*} [Fintype ιL]
    (jobs : ιL → LinearJob) {S : Schedule ιL}
    (hS : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S)
    {H : ℕ} (hH : ∀ t, H ≤ t → S t = none) :
    linTotalCost jobs S = ∑ t ∈ Finset.range H, activeLinWeight jobs S t := by
  classical
  unfold activeLinWeight
  rw [Finset.sum_comm]
  unfold linTotalCost linJobPenalty
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcH : completionTime S i ≤ H := by
    have hspec := completionTime_spec hS (jobs i).procTime_pos
    by_contra hgt
    have hge : H ≤ completionTime S i - 1 := by omega
    have hnone := hH _ hge
    rw [hnone] at hspec
    simp at hspec
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  exact_mod_cast (active_card_eq_flowTime hS (jobs i).procTime_pos hcH).symm

/-- Every valid linear schedule incurs at least `∑ i, w_i * p_i` penalty. -/
theorem sum_weight_mul_procTime_le_linTotalCost {ιL : Type*} [Fintype ιL]
    (jobs : ιL → LinearJob) {S : Schedule ιL}
    (hS : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S) :
    ∑ i : ιL, (jobs i).weight * ((jobs i).procTime : ℝ) ≤ linTotalCost jobs S := by
  unfold linTotalCost linJobPenalty
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := release_add_procTime_le_completionTime hS (jobs i).procTime_pos
  have h2 : (jobs i).procTime ≤ completionTime S i - (jobs i).release := by omega
  have h3 : ((jobs i).procTime : ℝ) ≤ ((completionTime S i - (jobs i).release : ℕ) : ℝ) := by
    exact_mod_cast h2
  exact mul_le_mul_of_nonneg_left h3 (le_of_lt (jobs i).weight_pos)

/-- Every valid exponential schedule incurs at least `∑ i, s_i * x ^ p_i` penalty. -/
theorem sum_startPenalty_mul_pow_le_expTotalCost {ιE : Type*} [Fintype ιE]
    {x : ℝ} (hx : 1 ≤ x) (jobs : ιE → ExpJob) {S : Schedule ιE}
    (hS : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S) :
    ∑ i : ιE, (jobs i).startPenalty * x ^ (jobs i).procTime ≤ expTotalCost x jobs S := by
  unfold expTotalCost
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := release_add_procTime_le_completionTime hS (jobs i).procTime_pos
  have h2 : (jobs i).release ≤ completionTime S i := by omega
  have h3 : (jobs i).procTime ≤ completionTime S i - (jobs i).release := by omega
  rw [expJobPenalty_eq_pow x (jobs i) h2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx h3) (le_of_lt (jobs i).startPenalty_pos)

end PenaltiesAndCosts

section Policies

/-- Highest-Potential-First (HPF) policy on exponential jobs: at every timestep `t`, if any
exponential job is active, `S` processes an active exponential job with maximum potential. -/
def IsHPF {ιE : Type*} (x : ℝ) (jobs : ιE → ExpJob) (S : Schedule ιE) : Prop :=
  ∀ t : ℕ,
    (∃ i, IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t) →
    ∃ i, S t = some i ∧
      IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t ∧
      ∀ j, IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S j t →
        expPotential x (jobs j) (workDone S j t) t ≤
          expPotential x (jobs i) (workDone S i t) t

/-- Highest-Weight-First (HWF) policy on linear jobs: at every timestep `t`, if any linear
job is active, `S` processes an active linear job with maximum weight. -/
def IsHWF {ιL : Type*} (jobs : ιL → LinearJob) (S : Schedule ιL) : Prop :=
  ∀ t : ℕ,
    (∃ i, IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t) →
    ∃ i, S t = some i ∧
      IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t ∧
      ∀ j, IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S j t →
        (jobs j).weight ≤ (jobs i).weight

/-- Current penalty of a mixed job at time `t` (`w_l` for linear jobs, `s_e * x^(t - r_e)`
for exponential jobs), used by the Naïve algorithm in Section 3.1. -/
noncomputable def mixedCurrentPenalty {ιL ιE : Type*}
    (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob) (t : ℕ) : ιL ⊕ ιE → ℝ
  | Sum.inl l => (lin l).weight
  | Sum.inr e => expCurrentPenalty x (exp e) t

/-- The Naïve algorithm of Section 3.1: at every timestep `t`, if any job is active, process
an active job with maximum current penalty. -/
def IsNaive {ιL ιE : Type*} (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    (S : Schedule (ιL ⊕ ιE)) : Prop :=
  ∀ t : ℕ,
    (∃ j, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S j t) →
    ∃ j, S t = some j ∧
      IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S j t ∧
      ∀ k, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S k t →
        mixedCurrentPenalty x lin exp t k ≤ mixedCurrentPenalty x lin exp t j

/-- The threshold-based mixed algorithm of Section 3.2 with threshold `θ`:
at each timestep `t`, if some active exponential job has potential `> θ` (or no linear job
is active), process a maximum-potential active exponential job; otherwise process a
maximum-weight active linear job. -/
def IsThresholdAlg {ιL ιE : Type*} (x θ : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    (S : Schedule (ιL ⊕ ιE)) : Prop :=
  ∀ t : ℕ,
    let actL := fun l ↦ IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inl l) t
    let actE := fun e ↦ IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inr e) t
    let pot := fun e ↦ expPotential x (exp e) (workDone S (Sum.inr e) t) t
    ((∃ e, actE e ∧ θ < pot e) ∨ (¬ ∃ l, actL l) ∧ (∃ e, actE e) →
      ∃ e, S t = some (Sum.inr e) ∧ actE e ∧ ∀ e', actE e' → pot e' ≤ pot e) ∧
    ((∃ l, actL l) ∧ (∀ e, actE e → pot e ≤ θ) →
      ∃ l, S t = some (Sum.inl l) ∧ actL l ∧ ∀ l', actL l' → (lin l').weight ≤ (lin l).weight)

/-- The modified algorithm of Section 4 (`Always Exponential Before Linear`):
at each timestep `t`, if any exponential job is active, process a maximum-potential active
exponential job; otherwise, if any linear job is active, process a maximum-weight active
linear job. -/
def IsExpFirstAlg {ιL ιE : Type*} (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    (S : Schedule (ιL ⊕ ιE)) : Prop :=
  ∀ t : ℕ,
    let actL := fun l ↦ IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inl l) t
    let actE := fun e ↦ IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inr e) t
    let pot := fun e ↦ expPotential x (exp e) (workDone S (Sum.inr e) t) t
    ((∃ e, actE e) →
      ∃ e, S t = some (Sum.inr e) ∧ actE e ∧ ∀ e', actE e' → pot e' ≤ pot e) ∧
    ((¬ ∃ e, actE e) ∧ (∃ l, actL l) →
      ∃ l, S t = some (Sum.inl l) ∧ actL l ∧ ∀ l', actL l' → (lin l').weight ≤ (lin l).weight)

/-- Characterization of `IsHPF`. -/
theorem isHPF_iff {ιE : Type*} (x : ℝ) (jobs : ιE → ExpJob) (S : Schedule ιE) :
    IsHPF x jobs S ↔
      ∀ t : ℕ,
        (∃ i, IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t) →
        ∃ i, S t = some i ∧
          IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t ∧
          ∀ j, IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S j t →
            expPotential x (jobs j) (workDone S j t) t ≤
              expPotential x (jobs i) (workDone S i t) t := by
  rfl

/-- Characterization of `IsHWF`. -/
theorem isHWF_iff {ιL : Type*} (jobs : ιL → LinearJob) (S : Schedule ιL) :
    IsHWF jobs S ↔
      ∀ t : ℕ,
        (∃ i, IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t) →
        ∃ i, S t = some i ∧
          IsActive (fun j ↦ (jobs j).release) (fun j ↦ (jobs j).procTime) S i t ∧
          ∀ j, IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S j t →
            (jobs j).weight ≤ (jobs i).weight := by
  rfl

@[simp]
theorem mixedCurrentPenalty_inl {ιL ιE : Type*}
    (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob) (t : ℕ) (l : ιL) :
    mixedCurrentPenalty x lin exp t (Sum.inl l) = (lin l).weight := by
  rfl

@[simp]
theorem mixedCurrentPenalty_inr {ιL ιE : Type*}
    (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob) (t : ℕ) (e : ιE) :
    mixedCurrentPenalty x lin exp t (Sum.inr e) = expCurrentPenalty x (exp e) t := by
  rfl

/-- Characterization of `IsNaive`. -/
theorem isNaive_iff {ιL ιE : Type*} (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    (S : Schedule (ιL ⊕ ιE)) :
    IsNaive x lin exp S ↔
      ∀ t : ℕ,
        (∃ j, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S j t) →
        ∃ j, S t = some j ∧
          IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S j t ∧
          ∀ k, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S k t →
            mixedCurrentPenalty x lin exp t k ≤ mixedCurrentPenalty x lin exp t j := by
  rfl

/-- Characterization of `IsThresholdAlg`. -/
theorem isThresholdAlg_iff {ιL ιE : Type*} (x θ : ℝ)
    (lin : ιL → LinearJob) (exp : ιE → ExpJob) (S : Schedule (ιL ⊕ ιE)) :
    IsThresholdAlg x θ lin exp S ↔
      ∀ t : ℕ,
        let actL := fun l ↦
          IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inl l) t
        let actE := fun e ↦
          IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inr e) t
        let pot := fun e ↦ expPotential x (exp e) (workDone S (Sum.inr e) t) t
        ((∃ e, actE e ∧ θ < pot e) ∨ (¬ ∃ l, actL l) ∧ (∃ e, actE e) →
          ∃ e, S t = some (Sum.inr e) ∧ actE e ∧ ∀ e', actE e' → pot e' ≤ pot e) ∧
        ((∃ l, actL l) ∧ (∀ e, actE e → pot e ≤ θ) →
          ∃ l, S t = some (Sum.inl l) ∧ actL l ∧
            ∀ l', actL l' → (lin l').weight ≤ (lin l).weight) := by
  rfl

/-- Characterization of `IsExpFirstAlg`. -/
theorem isExpFirstAlg_iff {ιL ιE : Type*} (x : ℝ)
    (lin : ιL → LinearJob) (exp : ιE → ExpJob) (S : Schedule (ιL ⊕ ιE)) :
    IsExpFirstAlg x lin exp S ↔
      ∀ t : ℕ,
        let actL := fun l ↦
          IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inl l) t
        let actE := fun e ↦
          IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inr e) t
        let pot := fun e ↦ expPotential x (exp e) (workDone S (Sum.inr e) t) t
        ((∃ e, actE e) →
          ∃ e, S t = some (Sum.inr e) ∧ actE e ∧ ∀ e', actE e' → pot e' ≤ pot e) ∧
        ((¬ ∃ e, actE e) ∧ (∃ l, actL l) →
          ∃ l, S t = some (Sum.inl l) ∧ actL l ∧
            ∀ l', actL l' → (lin l').weight ≤ (lin l).weight) := by
  rfl

end Policies

section GreedyBuilder

/-- Single step of the generic greedy schedule builder: returns `(chosen?, nextWork)`. -/
private noncomputable def greedyStep {ι : Type*} [Fintype ι]
    (r p : ι → ℕ) (score : ℕ → (ι → ℕ) → ι → ℝ) (t : ℕ) (w : ι → ℕ) :
    Option ι × (ι → ℕ) := by
  classical
  let act : Finset ι := Finset.univ.filter (fun i ↦ r i ≤ t ∧ w i < p i)
  exact if h : act.Nonempty then
    let chosen := (Finset.exists_max_image act (score t w) h).choose
    (some chosen, Function.update w chosen (w chosen + 1))
  else
    (none, w)

/-- Cumulative work table produced by `greedyStep` after `t` timesteps. -/
private noncomputable def greedyWork {ι : Type*} [Fintype ι]
    (r p : ι → ℕ) (score : ℕ → (ι → ℕ) → ι → ℝ) : ℕ → (ι → ℕ)
  | 0 => fun _ ↦ 0
  | t + 1 => (greedyStep r p score t (greedyWork r p score t)).2

/-- The greedy schedule defined by `score` at every timestep `t`. -/
noncomputable def greedySchedule {ι : Type*} [Fintype ι]
    (r p : ι → ℕ) (score : ℕ → (ι → ℕ) → ι → ℝ) : Schedule ι :=
  fun t ↦ (greedyStep r p score t (greedyWork r p score t)).1

private lemma greedyStep_spec {ι : Type*} [Fintype ι]
    (r p : ι → ℕ) (score : ℕ → (ι → ℕ) → ι → ℝ) (t : ℕ) (w : ι → ℕ) :
    ((∃ i, r i ≤ t ∧ w i < p i) →
      ∃ i, (greedyStep r p score t w).1 = some i ∧
        r i ≤ t ∧ w i < p i ∧
        (∀ j, r j ≤ t ∧ w j < p j → score t w j ≤ score t w i) ∧
        (greedyStep r p score t w).2 i = w i + 1 ∧
        (∀ j, j ≠ i → (greedyStep r p score t w).2 j = w j)) ∧
    ((¬ ∃ i, r i ≤ t ∧ w i < p i) →
      (greedyStep r p score t w).1 = none ∧ (greedyStep r p score t w).2 = w) := by
  classical
  unfold greedyStep
  dsimp only
  constructor
  · intro ⟨i₀, hi₀⟩
    split_ifs with hne
    · set chosen := (Finset.exists_max_image _ (score t w) hne).choose
      have hspec := (Finset.exists_max_image _ (score t w) hne).choose_spec
      have hact_c : r chosen ≤ t ∧ w chosen < p chosen := (Finset.mem_filter.mp hspec.1).2
      refine ⟨chosen, rfl, hact_c.1, hact_c.2, ?_, ?_, ?_⟩
      · intro j hj
        exact hspec.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      · exact Function.update_self chosen (w chosen + 1) w
      · intro j hji
        exact Function.update_of_ne hji (w chosen + 1) w
    · exact absurd ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩ hne
  · intro hno
    split_ifs with hne
    · rcases hne with ⟨i, hi⟩
      exact absurd ⟨i, (Finset.mem_filter.mp hi).2⟩ hno
    · exact ⟨rfl, rfl⟩

private lemma workDone_greedySchedule_eq {ι : Type*} [Fintype ι]
    (r p : ι → ℕ) (score : ℕ → (ι → ℕ) → ι → ℝ) :
    ∀ t i, workDone (greedySchedule r p score) i t = greedyWork r p score t i := by
  intro t
  induction t with
  | zero =>
    intro i
    simp [workDone, greedyWork]
  | succ k ih =>
    intro i
    classical
    rw [workDone_succ, ih i]
    change greedyWork r p score k i +
        (if (greedyStep r p score k (greedyWork r p score k)).1 = some i then 1 else 0) =
      (greedyStep r p score k (greedyWork r p score k)).2 i
    by_cases hact : ∃ j, r j ≤ k ∧ greedyWork r p score k j < p j
    · rcases (greedyStep_spec r p score k (greedyWork r p score k)).1 hact with
        ⟨chosen, h1, _, _, _, h2eq, h2ne⟩
      rw [h1]
      by_cases hi : i = chosen
      · subst hi
        simp [h2eq]
      · have hne : some chosen ≠ some i := fun h ↦ hi (Option.some.inj h).symm
        simp [hne, h2ne i hi]
    · rcases (greedyStep_spec r p score k (greedyWork r p score k)).2 hact with ⟨h1, h2⟩
      rw [h1, h2]
      simp

/-- At every timestep `t`, `greedySchedule` either picks an active job maximizing `score`
(if any is active) or is idle (if none is active). -/
theorem greedySchedule_spec {ι : Type*} [Fintype ι]
    (r p : ι → ℕ) (score : ℕ → (ι → ℕ) → ι → ℝ) (t : ℕ) :
    ((∃ i, IsActive r p (greedySchedule r p score) i t) →
      ∃ i, greedySchedule r p score t = some i ∧
        IsActive r p (greedySchedule r p score) i t ∧
        ∀ j, IsActive r p (greedySchedule r p score) j t →
          score t (fun k ↦ workDone (greedySchedule r p score) k t) j ≤
            score t (fun k ↦ workDone (greedySchedule r p score) k t) i) ∧
    ((¬ ∃ i, IsActive r p (greedySchedule r p score) i t) →
      greedySchedule r p score t = none) := by
  have hw : (fun k ↦ workDone (greedySchedule r p score) k t) = greedyWork r p score t :=
    funext (workDone_greedySchedule_eq r p score t)
  have hact_iff : ∀ j, IsActive r p (greedySchedule r p score) j t ↔
      r j ≤ t ∧ greedyWork r p score t j < p j := by
    intro j
    simp [IsActive, workDone_greedySchedule_eq]
  constructor
  · intro ⟨i₀, hi₀⟩
    rcases (greedyStep_spec r p score t (greedyWork r p score t)).1
      ⟨i₀, (hact_iff i₀).mp hi₀⟩ with ⟨i, h1, hri, hwi, hmax, _, _⟩
    refine ⟨i, h1, (hact_iff i).mpr ⟨hri, hwi⟩, fun j hj ↦ ?_⟩
    rw [hw]
    exact hmax j ((hact_iff j).mp hj)
  · intro hno
    have hno' : ¬ ∃ j, r j ≤ t ∧ greedyWork r p score t j < p j :=
      fun ⟨j, hj⟩ ↦ hno ⟨j, (hact_iff j).mpr hj⟩
    exact ((greedyStep_spec r p score t (greedyWork r p score t)).2 hno').1

/-- `greedySchedule` is always a valid schedule on any finite job set `[Fintype ι]`. -/
theorem isValidSchedule_greedySchedule {ι : Type*} [Fintype ι]
    (r p : ι → ℕ) (score : ℕ → (ι → ℕ) → ι → ℝ) :
    IsValidSchedule r p (greedySchedule r p score) := by
  classical
  have hrel : ∀ t i, greedySchedule r p score t = some i → r i ≤ t := by
    intro t i hSt
    by_cases hact : ∃ j, IsActive r p (greedySchedule r p score) j t
    · rcases (greedySchedule_spec r p score t).1 hact with ⟨j, hSj, hjact, _⟩
      rw [hSj] at hSt
      have hij := Option.some.inj hSt
      subst hij
      exact hjact.1
    · rw [(greedySchedule_spec r p score t).2 hact] at hSt
      simp at hSt
  have hwle : ∀ t i, workDone (greedySchedule r p score) i t ≤ p i := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      by_cases hSk : greedySchedule r p score k = some i
      · rw [workDone_succ_eq_self _ hSk]
        have hact : ∃ j, IsActive r p (greedySchedule r p score) j k := by
          by_contra hno
          rw [(greedySchedule_spec r p score k).2 hno] at hSk
          simp at hSk
        rcases (greedySchedule_spec r p score k).1 hact with ⟨j, hSj, hjact, _⟩
        rw [hSj] at hSk
        have hij := Option.some.inj hSk
        subst hij
        exact hjact.2
      · rw [workDone_succ_of_ne _ hSk]
        exact ih i
  set R : ℕ := Finset.univ.sup r
  set P : ℕ := ∑ i : ι, p i
  set H : ℕ := R + P
  have hdone : ∀ i : ι, workDone (greedySchedule r p score) i H = p i := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    have hltH : workDone (greedySchedule r p score) i₀ H < p i₀ :=
      lt_of_le_of_ne (hwle H i₀) hi₀
    have hbusy : ∀ t ∈ Finset.Ico R H, (greedySchedule r p score t).isSome := by
      intro t ht
      have hRt : R ≤ t := (Finset.mem_Ico.mp ht).1
      have htH : t < H := (Finset.mem_Ico.mp ht).2
      have hact : ∃ j, IsActive r p (greedySchedule r p score) j t := by
        refine ⟨i₀, ?_, ?_⟩
        · exact le_trans (Finset.le_sup (Finset.mem_univ i₀)) hRt
        · exact lt_of_le_of_lt (workDone_mono _ i₀ (le_of_lt htH)) hltH
      rcases (greedySchedule_spec r p score t).1 hact with ⟨j, hSj, _, _⟩
      simp [hSj]
    have hsum1 : ∑ i : ι, (workDone (greedySchedule r p score) i H -
        workDone (greedySchedule r p score) i R) = P := by
      have hcard : ((Finset.Ico R H).filter
          (fun τ ↦ (greedySchedule r p score τ).isSome)).card = P := by
        rw [Finset.filter_true_of_mem hbusy, Nat.card_Ico]
        omega
      have hsum_all : ∑ i : ι, workDone (greedySchedule r p score) i H =
          ∑ i : ι, workDone (greedySchedule r p score) i R +
          ((Finset.Ico R H).filter (fun τ ↦ (greedySchedule r p score τ).isSome)).card := by
        rw [sum_workDone_eq_busy_card, sum_workDone_eq_busy_card]
        have hdisj : Disjoint
            ((Finset.range R).filter (fun τ ↦ (greedySchedule r p score τ).isSome))
            ((Finset.Ico R H).filter (fun τ ↦ (greedySchedule r p score τ).isSome)) := by
          rw [Finset.disjoint_left]
          intro τ h1 h2
          have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
          have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
          omega
        have hunion : (Finset.range H).filter (fun τ ↦ (greedySchedule r p score τ).isSome) =
            (Finset.range R).filter (fun τ ↦ (greedySchedule r p score τ).isSome) ∪
            (Finset.Ico R H).filter (fun τ ↦ (greedySchedule r p score τ).isSome) := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          constructor
          · intro ⟨hτ, hb⟩
            by_cases h1 : τ < R
            · exact Or.inl ⟨h1, hb⟩
            · exact Or.inr ⟨⟨Nat.le_of_not_lt h1, hτ⟩, hb⟩
          · rintro (⟨h1, hb⟩ | ⟨⟨_, h2⟩, hb⟩)
            · exact ⟨by omega, hb⟩
            · exact ⟨h2, hb⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hsum_sub :
          ∑ i : ι, (workDone (greedySchedule r p score) i H -
            workDone (greedySchedule r p score) i R) +
          ∑ i : ι, workDone (greedySchedule r p score) i R =
          ∑ i : ι, workDone (greedySchedule r p score) i H := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (workDone_mono _ i (by omega))
      omega
    have hsum_lt : ∑ i : ι, workDone (greedySchedule r p score) i H < P :=
      Finset.sum_lt_sum (fun i _ ↦ hwle H i) ⟨i₀, Finset.mem_univ i₀, hltH⟩
    have hsum_ge : P ≤ ∑ i : ι, workDone (greedySchedule r p score) i H := by
      calc P = ∑ i : ι, (workDone (greedySchedule r p score) i H -
              workDone (greedySchedule r p score) i R) := hsum1.symm
        _ ≤ ∑ i : ι, workDone (greedySchedule r p score) i H :=
            Finset.sum_le_sum (fun i _ ↦ Nat.sub_le _ _)
    omega
  refine ⟨H, ?_, hrel, hdone⟩
  intro t ht
  apply (greedySchedule_spec r p score t).2
  rintro ⟨i, _, hi⟩
  have h1 : p i = workDone (greedySchedule r p score) i H := (hdone i).symm
  have h2 : workDone (greedySchedule r p score) i H ≤ workDone (greedySchedule r p score) i t :=
    workDone_mono _ i ht
  omega

/-- Every finite set of exponential jobs admits a valid HPF schedule. -/
theorem exists_valid_hpf {ιE : Type*} [Finite ιE] (x : ℝ) (jobs : ιE → ExpJob) :
    ∃ S : Schedule ιE,
      IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S ∧
      IsHPF x jobs S := by
  let _ : Fintype ιE := Fintype.ofFinite ιE
  let score : ℕ → (ιE → ℕ) → ιE → ℝ := fun t w i ↦ expPotential x (jobs i) (w i) t
  refine ⟨greedySchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) score,
    isValidSchedule_greedySchedule _ _ _, ?_⟩
  intro t hact
  exact (greedySchedule_spec _ _ score t).1 hact

/-- Every finite set of linear jobs admits a valid HWF schedule. -/
theorem exists_valid_hwf {ιL : Type*} [Finite ιL] (jobs : ιL → LinearJob) :
    ∃ S : Schedule ιL,
      IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S ∧
      IsHWF jobs S := by
  let _ : Fintype ιL := Fintype.ofFinite ιL
  let score : ℕ → (ιL → ℕ) → ιL → ℝ := fun _ _ i ↦ (jobs i).weight
  refine ⟨greedySchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) score,
    isValidSchedule_greedySchedule _ _ _, ?_⟩
  intro t hact
  exact (greedySchedule_spec _ _ score t).1 hact

/-- Every finite mixed instance admits a valid Naïve schedule. -/
theorem exists_valid_naive {ιL ιE : Type*} [Finite ιL] [Finite ιE]
    (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob) :
    ∃ S : Schedule (ιL ⊕ ιE),
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S ∧
      IsNaive x lin exp S := by
  let _ : Fintype ιL := Fintype.ofFinite ιL
  let _ : Fintype ιE := Fintype.ofFinite ιE
  let score : ℕ → (ιL ⊕ ιE → ℕ) → ιL ⊕ ιE → ℝ := fun t _ j ↦ mixedCurrentPenalty x lin exp t j
  refine ⟨greedySchedule (mixedRelease lin exp) (mixedProcTime lin exp) score,
    isValidSchedule_greedySchedule _ _ _, ?_⟩
  intro t hact
  exact (greedySchedule_spec _ _ score t).1 hact

/-- Every finite mixed instance admits a valid threshold-algorithm schedule for any `θ`. -/
theorem exists_valid_thresholdAlg {ιL ιE : Type*} [Finite ιL] [Finite ιE]
    (x θ : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob) :
    ∃ S : Schedule (ιL ⊕ ιE),
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S ∧
      IsThresholdAlg x θ lin exp S := by
  classical
  let _ : Fintype ιL := Fintype.ofFinite ιL
  let _ : Fintype ιE := Fintype.ofFinite ιE
  let B : ℝ := (Finset.univ.sum (fun l : ιL ↦ (lin l).weight)) + 1
  have hB : ∀ l : ιL, (lin l).weight < B := by
    intro l
    have hle : (lin l).weight ≤ Finset.univ.sum (fun l' : ιL ↦ (lin l').weight) :=
      Finset.single_le_sum (fun l' _ ↦ le_of_lt (lin l').weight_pos) (Finset.mem_univ l)
    linarith
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ Finset.univ.sum (fun l' : ιL ↦ (lin l').weight) :=
      Finset.sum_nonneg (fun l' _ ↦ le_of_lt (lin l').weight_pos)
    linarith
  let score : ℕ → (ιL ⊕ ιE → ℕ) → ιL ⊕ ιE → ℝ := fun t w j ↦
    match j with
    | Sum.inl l => (lin l).weight
    | Sum.inr e =>
      let pot := expPotential x (exp e) (w (Sum.inr e)) t
      if θ < pot then B + 1 + (pot - θ) else -(1 + (θ - pot))
  refine ⟨greedySchedule (mixedRelease lin exp) (mixedProcTime lin exp) score,
    isValidSchedule_greedySchedule _ _ _, ?_⟩
  intro t
  have hspec := (greedySchedule_spec (mixedRelease lin exp) (mixedProcTime lin exp) score t).1
  set S := greedySchedule (mixedRelease lin exp) (mixedProcTime lin exp) score
  set actL := fun l ↦ IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inl l) t
  set actE := fun e ↦ IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inr e) t
  set pot := fun e ↦ expPotential x (exp e) (workDone S (Sum.inr e) t) t
  have hscore_L : ∀ l, score t (fun k ↦ workDone S k t) (Sum.inl l) = (lin l).weight := fun _ ↦ rfl
  have hscore_E : ∀ e, score t (fun k ↦ workDone S k t) (Sum.inr e) =
      if θ < pot e then B + 1 + (pot e - θ) else -(1 + (θ - pot e)) := fun _ ↦ rfl
  constructor
  · rintro (⟨e₀, he₀, hθ⟩ | ⟨hnoL, ⟨e₀, he₀⟩⟩)
    · rcases hspec ⟨Sum.inr e₀, he₀⟩ with ⟨j, hSj, hjact, hjmax⟩
      cases j with
      | inl l =>
        have h1 : score t (fun k ↦ workDone S k t) (Sum.inr e₀) ≤
            score t (fun k ↦ workDone S k t) (Sum.inl l) := hjmax (Sum.inr e₀) he₀
        rw [hscore_E, hscore_L] at h1
        simp only [hθ, ↓reduceIte] at h1
        have h2 := hB l
        linarith
      | inr e =>
        refine ⟨e, hSj, hjact, fun e' he' ↦ ?_⟩
        have h1 : score t (fun k ↦ workDone S k t) (Sum.inr e') ≤
            score t (fun k ↦ workDone S k t) (Sum.inr e) := hjmax (Sum.inr e') he'
        rw [hscore_E, hscore_E] at h1
        have he_gt : θ < pot e := by
          by_contra hle
          push Not at hle
          have h0 : score t (fun k ↦ workDone S k t) (Sum.inr e₀) ≤
              score t (fun k ↦ workDone S k t) (Sum.inr e) := hjmax (Sum.inr e₀) he₀
          rw [hscore_E, hscore_E] at h0
          simp only [hθ, not_lt.mpr hle, ↓reduceIte] at h0
          linarith
        by_cases he'_gt : θ < pot e'
        · simp only [he_gt, he'_gt, ↓reduceIte] at h1
          linarith
        · push Not at he'_gt
          linarith
    · rcases hspec ⟨Sum.inr e₀, he₀⟩ with ⟨j, hSj, hjact, hjmax⟩
      cases j with
      | inl l => exact absurd ⟨l, hjact⟩ hnoL
      | inr e =>
        refine ⟨e, hSj, hjact, fun e' he' ↦ ?_⟩
        have h1 : score t (fun k ↦ workDone S k t) (Sum.inr e') ≤
            score t (fun k ↦ workDone S k t) (Sum.inr e) := hjmax (Sum.inr e') he'
        rw [hscore_E, hscore_E] at h1
        by_cases he_gt : θ < pot e <;> by_cases he'_gt : θ < pot e'
        · simp only [he_gt, he'_gt, ↓reduceIte] at h1
          linarith
        · push Not at he'_gt
          linarith
        · push Not at he_gt
          simp only [not_lt.mpr he_gt, he'_gt, ↓reduceIte] at h1
          linarith
        · push Not at he_gt he'_gt
          simp only [not_lt.mpr he_gt, not_lt.mpr he'_gt, ↓reduceIte] at h1
          linarith
  · rintro ⟨⟨l₀, hl₀⟩, hleθ⟩
    rcases hspec ⟨Sum.inl l₀, hl₀⟩ with ⟨j, hSj, hjact, hjmax⟩
    cases j with
    | inr e =>
      have h1 : score t (fun k ↦ workDone S k t) (Sum.inl l₀) ≤
          score t (fun k ↦ workDone S k t) (Sum.inr e) := hjmax (Sum.inl l₀) hl₀
      rw [hscore_L, hscore_E] at h1
      have hle := hleθ e hjact
      simp only [not_lt.mpr hle, ↓reduceIte] at h1
      have hpos := (lin l₀).weight_pos
      linarith
    | inl l =>
      refine ⟨l, hSj, hjact, fun l' hl' ↦ ?_⟩
      exact hjmax (Sum.inl l') hl'

/-- Every finite mixed instance admits a valid `IsExpFirstAlg` schedule (Section 4). -/
theorem exists_valid_expFirstAlg {ιL ιE : Type*} [Finite ιL] [Finite ιE]
    {x : ℝ} (hx : 0 < x) (lin : ιL → LinearJob) (exp : ιE → ExpJob) :
    ∃ S : Schedule (ιL ⊕ ιE),
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S ∧
      IsExpFirstAlg x lin exp S := by
  obtain ⟨S, hval, hth⟩ := exists_valid_thresholdAlg x 0 lin exp
  refine ⟨S, hval, fun t ↦ ?_⟩
  rcases hth t with ⟨hE, hL⟩
  refine ⟨fun ⟨e₀, he₀⟩ ↦ hE (Or.inl ⟨e₀, he₀, expPotential_pos hx _ _ _⟩), ?_⟩
  rintro ⟨hnoE, hl⟩
  exact hL ⟨hl, fun e he ↦ absurd ⟨e, he⟩ hnoE⟩

end GreedyBuilder

end Papers.arxiv_2301_10377
