module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim A. Mottu, "Real Time Proportional
   Throughput Maximization: How much advance notice should you give your scheduler?",
   arXiv:2511.16023, https://arxiv.org/abs/2511.16023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real-Time Throughput Maximization with Advance Notice: Core Definitions

Core data structures and semantic API for Nadim A. Mottu, *"Real Time Proportional Throughput
Maximization: How much advance notice should you give your scheduler?"* (`arXiv:2511.16023`).

## Main definitions

- `Papers.arxiv_2511_16023.Job`: a real-time job `(a, r, p, d) ∈ ℝ≥0⁴` (`main.tex:50`).
- `Papers.arxiv_2511_16023.WeightedJob`: a weighted job `(a, r, p, d, w) ∈ ℝ≥0⁵`
  (`main.tex:333`).
- `Papers.arxiv_2511_16023.HasAdvanceNotice`: Definition 1.1 (`t-ad`, `main.tex:72-74`),
  requiring `r - a ≥ t * p`.
- `Papers.arxiv_2511_16023.IsValidSchedule` and
  `Papers.arxiv_2511_16023.IsValidWeightedSchedule`: non-preemptive real-time schedules with
  disjoint execution intervals `[s_i, s_i + p_i)` inside `[r_i, d_i]` (`main.tex:50`).
- `Papers.arxiv_2511_16023.optValue` and `Papers.arxiv_2511_16023.weightedOptValue`: optimal
  offline throughput (attained on every finite job sequence by a valid schedule).
- `Papers.arxiv_2511_16023.OnlineAlgorithm` and
  `Papers.arxiv_2511_16023.WeightedOnlineAlgorithm`: causal online non-preemptive schedulers
  (`main.tex:50`).
- `Papers.arxiv_2511_16023.AchievesCompetitiveRatio` and
  `Papers.arxiv_2511_16023.AchievesWeightedCompetitiveRatio`: asymptotic competitive ratio
  `liminf_{Opt(J) → ∞} Alg(J) / Opt(J) ≥ c` (`main.tex:65`).
- `Papers.arxiv_2511_16023.IsFRelated` (Definition 3.1, `main.tex:337-340`),
  `Papers.arxiv_2511_16023.IsCBenevolent` (Definition 3.2, `main.tex:344-351`), and
  `Papers.arxiv_2511_16023.IsUnweighted` (Definition 3.3, `main.tex:376-378`).

## References

- Nadim A. Mottu, *Real Time Proportional Throughput Maximization: How much advance notice should
  you give your scheduler?*, `arXiv:2511.16023`.
- Gerhard J. Woeginger, *On-line scheduling of jobs with fixed start and end times*, Theoretical
  Computer Science 130 (1994), 5–16.
-/

public section

namespace Papers.arxiv_2511_16023

/-- A real-time job `J = (a, r, p, d) ∈ ℝ≥0⁴` (`main.tex:50`), consisting of an announcement time
`a`, release time `r`, processing time `p`, and deadline `d`. -/
@[ext]
structure Job where
  /-- Announcement time `a_i ≥ 0`. -/
  a : ℝ
  /-- Release time `r_i ≥ 0`. -/
  r : ℝ
  /-- Processing time `p_i ≥ 0`. -/
  p : ℝ
  /-- Deadline `d_i ≥ 0`. -/
  d : ℝ
  /-- Nonnegativity of announcement time. -/
  ha : 0 ≤ a
  /-- Nonnegativity of release time. -/
  hr : 0 ≤ r
  /-- Nonnegativity of processing time. -/
  hp : 0 ≤ p
  /-- Nonnegativity of deadline. -/
  hd : 0 ≤ d

/-- A weighted real-time job `J = (a, r, p, d, w) ∈ ℝ≥0⁵` (`main.tex:333`). -/
@[ext]
structure WeightedJob extends Job where
  /-- Job weight `w_i ≥ 0`. -/
  w : ℝ
  /-- Nonnegativity of weight. -/
  hw : 0 ≤ w

/-- Execution interval `[s, s + J.p)` of a job `J` started at time `s` (`main.tex:50`). -/
def Job.execInterval (J : Job) (s : ℝ) : Set ℝ :=
  Set.Ico s (s + J.p)

theorem Job.mem_execInterval_iff {J : Job} {s x : ℝ} :
    x ∈ J.execInterval s ↔ s ≤ x ∧ x < s + J.p := by
  rfl

theorem Job.disjoint_execInterval_of_le {J₁ J₂ : Job} {s₁ s₂ : ℝ} (h : s₁ + J₁.p ≤ s₂) :
    Disjoint (J₁.execInterval s₁) (J₂.execInterval s₂) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [Job.mem_execInterval_iff] at hx₁ hx₂
  linarith

theorem Job.disjoint_execInterval_iff {J₁ J₂ : Job} {s₁ s₂ : ℝ}
    (hp₁ : 0 < J₁.p) (hp₂ : 0 < J₂.p) :
    Disjoint (J₁.execInterval s₁) (J₂.execInterval s₂) ↔
      s₁ + J₁.p ≤ s₂ ∨ s₂ + J₂.p ≤ s₁ := by
  constructor
  · intro hdisj
    by_contra h
    push Not at h
    rcases h with ⟨h₁, h₂⟩
    have hmem₁ : max s₁ s₂ ∈ J₁.execInterval s₁ := by
      rw [Job.mem_execInterval_iff]
      exact ⟨le_max_left _ _, max_lt (by linarith) h₁⟩
    have hmem₂ : max s₁ s₂ ∈ J₂.execInterval s₂ := by
      rw [Job.mem_execInterval_iff]
      exact ⟨le_max_right _ _, max_lt h₂ (by linarith)⟩
    exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
  · intro h
    rcases h with h₁ | h₂
    · exact Job.disjoint_execInterval_of_le h₁
    · exact (Job.disjoint_execInterval_of_le h₂).symm

/-- Definition 1.1 (`t-ad`, `main.tex:72-74`): a job `J` has `t`-advance-notice (`t ≥ 0`) if
`r - a ≥ t * p`. -/
def HasAdvanceNotice (t : ℝ) (J : Job) : Prop :=
  t * J.p ≤ J.r - J.a

theorem hasAdvanceNotice_iff {t : ℝ} {J : Job} :
    HasAdvanceNotice t J ↔ t * J.p ≤ J.r - J.a := by
  rfl

theorem HasAdvanceNotice.mono {t₁ t₂ : ℝ} {J : Job} (ht : t₁ ≤ t₂)
    (h : HasAdvanceNotice t₂ J) : HasAdvanceNotice t₁ J := by
  rw [hasAdvanceNotice_iff] at h ⊢
  have hmul : t₁ * J.p ≤ t₂ * J.p := mul_le_mul_of_nonneg_right ht J.hp
  exact le_trans hmul h

theorem HasAdvanceNotice.a_le_r {t : ℝ} {J : Job} (ht : 0 ≤ t)
    (h : HasAdvanceNotice t J) : J.a ≤ J.r := by
  rw [hasAdvanceNotice_iff] at h
  have hmul : 0 ≤ t * J.p := mul_nonneg ht J.hp
  linarith

/-- Every job in a sequence `Js` has `t`-advance-notice. -/
def AllAdvanceNotice (t : ℝ) (Js : List Job) : Prop :=
  ∀ J ∈ Js, HasAdvanceNotice t J

theorem allAdvanceNotice_iff {t : ℝ} {Js : List Job} :
    AllAdvanceNotice t Js ↔ ∀ J ∈ Js, HasAdvanceNotice t J := by
  rfl

theorem AllAdvanceNotice.mono {t₁ t₂ : ℝ} {Js : List Job} (ht : t₁ ≤ t₂)
    (h : AllAdvanceNotice t₂ Js) : AllAdvanceNotice t₁ Js :=
  fun J hJ ↦ (h J hJ).mono ht

/-- Every weighted job in a sequence `Js` has `t`-advance-notice. -/
def AllWeightedAdvanceNotice (t : ℝ) (Js : List WeightedJob) : Prop :=
  ∀ J ∈ Js, HasAdvanceNotice t J.toJob

theorem allWeightedAdvanceNotice_iff {t : ℝ} {Js : List WeightedJob} :
    AllWeightedAdvanceNotice t Js ↔ ∀ J ∈ Js, HasAdvanceNotice t J.toJob := by
  rfl

/-- A non-preemptive real-time schedule `S : Fin Js.length → Option ℝ` on a finite job sequence
`Js` (`main.tex:50`): each scheduled job starts at or after its release time, finishes by its
deadline, and no two scheduled jobs overlap in execution time. -/
def IsValidSchedule (Js : List Job) (S : Fin Js.length → Option ℝ) : Prop :=
  (∀ (i : Fin Js.length) (s : ℝ), S i = some s →
      (Js[i]).r ≤ s ∧ s + (Js[i]).p ≤ (Js[i]).d) ∧
  (∀ (i j : Fin Js.length) (s₁ s₂ : ℝ), i ≠ j → S i = some s₁ → S j = some s₂ →
      Disjoint ((Js[i]).execInterval s₁) ((Js[j]).execInterval s₂))

theorem isValidSchedule_iff {Js : List Job} {S : Fin Js.length → Option ℝ} :
    IsValidSchedule Js S ↔
      (∀ (i : Fin Js.length) (s : ℝ), S i = some s →
          (Js[i]).r ≤ s ∧ s + (Js[i]).p ≤ (Js[i]).d) ∧
      (∀ (i j : Fin Js.length) (s₁ s₂ : ℝ), i ≠ j → S i = some s₁ → S j = some s₂ →
          Disjoint ((Js[i]).execInterval s₁) ((Js[j]).execInterval s₂)) := by
  rfl

theorem isValidSchedule_empty (Js : List Job) :
    IsValidSchedule Js (fun _ ↦ none) := by
  exact ⟨fun _ _ h ↦ (by cases h), fun _ _ _ _ _ h _ ↦ (by cases h)⟩

/-- Validity of a non-preemptive schedule on a weighted job sequence (`main.tex:50, 333`). -/
def IsValidWeightedSchedule (Js : List WeightedJob) (S : Fin Js.length → Option ℝ) : Prop :=
  (∀ (i : Fin Js.length) (s : ℝ), S i = some s →
      (Js[i]).r ≤ s ∧ s + (Js[i]).p ≤ (Js[i]).d) ∧
  (∀ (i j : Fin Js.length) (s₁ s₂ : ℝ), i ≠ j → S i = some s₁ → S j = some s₂ →
      Disjoint ((Js[i]).toJob.execInterval s₁) ((Js[j]).toJob.execInterval s₂))

theorem isValidWeightedSchedule_iff {Js : List WeightedJob} {S : Fin Js.length → Option ℝ} :
    IsValidWeightedSchedule Js S ↔
      (∀ (i : Fin Js.length) (s : ℝ), S i = some s →
          (Js[i]).r ≤ s ∧ s + (Js[i]).p ≤ (Js[i]).d) ∧
      (∀ (i j : Fin Js.length) (s₁ s₂ : ℝ), i ≠ j → S i = some s₁ → S j = some s₂ →
          Disjoint ((Js[i]).toJob.execInterval s₁) ((Js[j]).toJob.execInterval s₂)) := by
  rfl

theorem isValidWeightedSchedule_empty (Js : List WeightedJob) :
    IsValidWeightedSchedule Js (fun _ ↦ none) := by
  exact ⟨fun _ _ h ↦ (by cases h), fun _ _ _ _ _ h _ ↦ (by cases h)⟩

/-- Proportional throughput value of a schedule `S` on `Js`: sum of processing times of all
scheduled jobs (`main.tex:50`). -/
def scheduleValue (Js : List Job) (S : Fin Js.length → Option ℝ) : ℝ :=
  ∑ i : Fin Js.length, if (S i).isSome then (Js[i]).p else 0

theorem scheduleValue_eq_sum (Js : List Job) (S : Fin Js.length → Option ℝ) :
    scheduleValue Js S =
      ∑ i : Fin Js.length, if (S i).isSome then (Js[i]).p else 0 := by
  rfl

theorem scheduleValue_nonneg (Js : List Job) (S : Fin Js.length → Option ℝ) :
    0 ≤ scheduleValue Js S := by
  unfold scheduleValue
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (Js[i]).hp
  · exact le_rfl

theorem scheduleValue_empty (Js : List Job) :
    scheduleValue Js (fun _ ↦ none) = 0 := by
  simp [scheduleValue]

theorem scheduleValue_le_sum_all (Js : List Job) (S : Fin Js.length → Option ℝ) :
    scheduleValue Js S ≤ ∑ i : Fin Js.length, (Js[i]).p := by
  unfold scheduleValue
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact (Js[i]).hp

/-- Weighted throughput value of a schedule `S` on weighted jobs `Js` (`main.tex:50, 333`). -/
def weightedScheduleValue (Js : List WeightedJob) (S : Fin Js.length → Option ℝ) : ℝ :=
  ∑ i : Fin Js.length, if (S i).isSome then (Js[i]).w else 0

theorem weightedScheduleValue_eq_sum (Js : List WeightedJob) (S : Fin Js.length → Option ℝ) :
    weightedScheduleValue Js S =
      ∑ i : Fin Js.length, if (S i).isSome then (Js[i]).w else 0 := by
  rfl

theorem weightedScheduleValue_nonneg (Js : List WeightedJob) (S : Fin Js.length → Option ℝ) :
    0 ≤ weightedScheduleValue Js S := by
  unfold weightedScheduleValue
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (Js[i]).hw
  · exact le_rfl

theorem weightedScheduleValue_empty (Js : List WeightedJob) :
    weightedScheduleValue Js (fun _ ↦ none) = 0 := by
  simp [weightedScheduleValue]

/-- Finite set of scheduled index subsets realized by valid schedules on `Js`. -/
private noncomputable def validSubsets (Js : List Job) : Finset (Finset (Fin Js.length)) := by
  classical
  exact (Finset.univ : Finset (Fin Js.length)).powerset.filter fun A ↦
    ∃ S, IsValidSchedule Js S ∧ ∀ i, (S i).isSome = true ↔ i ∈ A

/-- Finite set of proportional throughput values achievable by valid schedules on `Js`. -/
private noncomputable def validValueFinset (Js : List Job) : Finset ℝ := by
  classical
  exact (validSubsets Js).image fun A ↦ ∑ i ∈ A, (Js[i]).p

private theorem validValueFinset_nonempty (Js : List Job) : (validValueFinset Js).Nonempty := by
  classical
  refine ⟨0, Finset.mem_image.mpr ⟨∅, ?_, by simp⟩⟩
  unfold validSubsets
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ ↦ none, isValidSchedule_empty Js, ?_⟩
  intro i
  simp

/-- Optimal offline proportional throughput `Opt(Js)` (`main.tex:67`). -/
noncomputable def optValue (Js : List Job) : ℝ :=
  (validValueFinset Js).max' (validValueFinset_nonempty Js)

theorem scheduleValue_le_optValue {Js : List Job} {S : Fin Js.length → Option ℝ}
    (hS : IsValidSchedule Js S) : scheduleValue Js S ≤ optValue Js := by
  classical
  let A : Finset (Fin Js.length) := Finset.univ.filter fun i ↦ (S i).isSome = true
  have hsum : (∑ i ∈ A, (Js[i]).p) = scheduleValue Js S := by
    unfold scheduleValue
    rw [Finset.sum_filter]
  refine Finset.le_max' (validValueFinset Js) (scheduleValue Js S) ?_
  unfold validValueFinset
  refine Finset.mem_image.mpr ⟨A, ?_, hsum⟩
  unfold validSubsets
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), S, hS, fun i ↦ ?_⟩
  simp [A]

theorem optValue_le_of_forall {Js : List Job} {B : ℝ}
    (hB : ∀ S, IsValidSchedule Js S → scheduleValue Js S ≤ B) : optValue Js ≤ B := by
  classical
  refine Finset.max'_le (validValueFinset Js) (validValueFinset_nonempty Js) B ?_
  intro v hv
  unfold validValueFinset at hv
  rcases Finset.mem_image.mp hv with ⟨A, hA, rfl⟩
  unfold validSubsets at hA
  rcases (Finset.mem_filter.mp hA).2 with ⟨S, hS, hSA⟩
  have heq : (∑ i ∈ A, (Js[i]).p) = scheduleValue Js S := by
    unfold scheduleValue
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [hSA i]
  rw [heq]
  exact hB S hS

theorem optValue_nonneg (Js : List Job) : 0 ≤ optValue Js := by
  simpa [scheduleValue_empty] using scheduleValue_le_optValue (isValidSchedule_empty Js)

theorem exists_optimal_schedule (Js : List Job) :
    ∃ S, IsValidSchedule Js S ∧ scheduleValue Js S = optValue Js := by
  classical
  have hmem := Finset.max'_mem (validValueFinset Js) (validValueFinset_nonempty Js)
  unfold validValueFinset at hmem
  rcases Finset.mem_image.mp hmem with ⟨A, hA, hval⟩
  unfold validSubsets at hA
  rcases (Finset.mem_filter.mp hA).2 with ⟨S, hS, hSA⟩
  refine ⟨S, hS, ?_⟩
  have heq : scheduleValue Js S = ∑ i ∈ A, (Js[i]).p := by
    unfold scheduleValue
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [hSA i]
  rw [heq, hval]
  rfl

/-- Finite set of scheduled index subsets realized by valid weighted schedules on `Js`. -/
private noncomputable def validWeightedSubsets (Js : List WeightedJob) :
    Finset (Finset (Fin Js.length)) := by
  classical
  exact (Finset.univ : Finset (Fin Js.length)).powerset.filter fun A ↦
    ∃ S, IsValidWeightedSchedule Js S ∧ ∀ i, (S i).isSome = true ↔ i ∈ A

/-- Finite set of weighted throughput values achievable by valid schedules on `Js`. -/
private noncomputable def validWeightedValueFinset (Js : List WeightedJob) : Finset ℝ := by
  classical
  exact (validWeightedSubsets Js).image fun A ↦ ∑ i ∈ A, (Js[i]).w

private theorem validWeightedValueFinset_nonempty (Js : List WeightedJob) :
    (validWeightedValueFinset Js).Nonempty := by
  classical
  refine ⟨0, Finset.mem_image.mpr ⟨∅, ?_, by simp⟩⟩
  unfold validWeightedSubsets
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ ↦ none, isValidWeightedSchedule_empty Js, ?_⟩
  intro i
  simp

/-- Optimal offline weighted throughput `Opt(Js)` (`main.tex:67, 333`). -/
noncomputable def weightedOptValue (Js : List WeightedJob) : ℝ :=
  (validWeightedValueFinset Js).max' (validWeightedValueFinset_nonempty Js)

theorem weightedScheduleValue_le_weightedOptValue {Js : List WeightedJob}
    {S : Fin Js.length → Option ℝ} (hS : IsValidWeightedSchedule Js S) :
    weightedScheduleValue Js S ≤ weightedOptValue Js := by
  classical
  let A : Finset (Fin Js.length) := Finset.univ.filter fun i ↦ (S i).isSome = true
  have hsum : (∑ i ∈ A, (Js[i]).w) = weightedScheduleValue Js S := by
    unfold weightedScheduleValue
    rw [Finset.sum_filter]
  refine Finset.le_max' (validWeightedValueFinset Js) (weightedScheduleValue Js S) ?_
  unfold validWeightedValueFinset
  refine Finset.mem_image.mpr ⟨A, ?_, hsum⟩
  unfold validWeightedSubsets
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), S, hS, fun i ↦ ?_⟩
  simp [A]

theorem weightedOptValue_le_of_forall {Js : List WeightedJob} {B : ℝ}
    (hB : ∀ S, IsValidWeightedSchedule Js S → weightedScheduleValue Js S ≤ B) :
    weightedOptValue Js ≤ B := by
  classical
  refine Finset.max'_le (validWeightedValueFinset Js) (validWeightedValueFinset_nonempty Js) B ?_
  intro v hv
  unfold validWeightedValueFinset at hv
  rcases Finset.mem_image.mp hv with ⟨A, hA, rfl⟩
  unfold validWeightedSubsets at hA
  rcases (Finset.mem_filter.mp hA).2 with ⟨S, hS, hSA⟩
  have heq : (∑ i ∈ A, (Js[i]).w) = weightedScheduleValue Js S := by
    unfold weightedScheduleValue
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [hSA i]
  rw [heq]
  exact hB S hS

theorem weightedOptValue_nonneg (Js : List WeightedJob) : 0 ≤ weightedOptValue Js := by
  simpa [weightedScheduleValue_empty] using
    weightedScheduleValue_le_weightedOptValue (isValidWeightedSchedule_empty Js)

theorem exists_optimal_weighted_schedule (Js : List WeightedJob) :
    ∃ S, IsValidWeightedSchedule Js S ∧ weightedScheduleValue Js S = weightedOptValue Js := by
  classical
  have hmem :=
    Finset.max'_mem (validWeightedValueFinset Js) (validWeightedValueFinset_nonempty Js)
  unfold validWeightedValueFinset at hmem
  rcases Finset.mem_image.mp hmem with ⟨A, hA, hval⟩
  unfold validWeightedSubsets at hA
  rcases (Finset.mem_filter.mp hA).2 with ⟨S, hS, hSA⟩
  refine ⟨S, hS, ?_⟩
  have heq : weightedScheduleValue Js S = ∑ i ∈ A, (Js[i]).w := by
    unfold weightedScheduleValue
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [hSA i]
  rw [heq, hval]
  rfl

/-- A deterministic non-preemptive online algorithm for real-time proportional throughput
(`main.tex:50`).

The causality field `causal` expresses the online restriction: appending future jobs `rest` that
are all announced strictly after time `τ` cannot change whether a previously present job is
scheduled at any start time `s ≤ τ`. -/
structure OnlineAlgorithm where
  /-- The schedule produced by the algorithm on a finite job sequence `Js`. -/
  sched : (Js : List Job) → Fin Js.length → Option ℝ
  /-- Every produced schedule is valid (feasible and non-preemptive). -/
  valid : ∀ Js, IsValidSchedule Js (sched Js)
  /-- Online causality: future jobs announced strictly after `τ` cannot alter scheduling
  decisions at times `s ≤ τ`. -/
  causal : ∀ (Js rest : List Job) (τ : ℝ), (∀ J ∈ rest, τ < J.a) →
    ∀ (i : Fin Js.length) (s : ℝ), s ≤ τ →
      (sched Js i = some s ↔
        sched (Js ++ rest) (i.castLE (by simp)) = some s)

/-- Throughput value `Alg(Js)` obtained by an online algorithm on `Js` (`main.tex:67`). -/
def algValue (alg : OnlineAlgorithm) (Js : List Job) : ℝ :=
  scheduleValue Js (alg.sched Js)

theorem algValue_eq_scheduleValue (alg : OnlineAlgorithm) (Js : List Job) :
    algValue alg Js = scheduleValue Js (alg.sched Js) := by
  rfl

theorem algValue_nonneg (alg : OnlineAlgorithm) (Js : List Job) :
    0 ≤ algValue alg Js :=
  scheduleValue_nonneg Js (alg.sched Js)

theorem algValue_le_optValue (alg : OnlineAlgorithm) (Js : List Job) :
    algValue alg Js ≤ optValue Js :=
  scheduleValue_le_optValue (alg.valid Js)

/-- A deterministic non-preemptive online algorithm for weighted real-time throughput
(`main.tex:50, 333`). -/
structure WeightedOnlineAlgorithm where
  /-- The schedule produced by the algorithm on a finite weighted job sequence `Js`. -/
  sched : (Js : List WeightedJob) → Fin Js.length → Option ℝ
  /-- Every produced schedule is valid (feasible and non-preemptive). -/
  valid : ∀ Js, IsValidWeightedSchedule Js (sched Js)
  /-- Online causality: future jobs announced strictly after `τ` cannot alter scheduling
  decisions at times `s ≤ τ`. -/
  causal : ∀ (Js rest : List WeightedJob) (τ : ℝ), (∀ J ∈ rest, τ < J.a) →
    ∀ (i : Fin Js.length) (s : ℝ), s ≤ τ →
      (sched Js i = some s ↔
        sched (Js ++ rest) (i.castLE (by simp)) = some s)

/-- Weighted throughput value `Alg(Js)` obtained by a weighted online algorithm on `Js`. -/
def weightedAlgValue (alg : WeightedOnlineAlgorithm) (Js : List WeightedJob) : ℝ :=
  weightedScheduleValue Js (alg.sched Js)

theorem weightedAlgValue_eq_weightedScheduleValue (alg : WeightedOnlineAlgorithm)
    (Js : List WeightedJob) :
    weightedAlgValue alg Js = weightedScheduleValue Js (alg.sched Js) := by
  rfl

theorem weightedAlgValue_nonneg (alg : WeightedOnlineAlgorithm) (Js : List WeightedJob) :
    0 ≤ weightedAlgValue alg Js :=
  weightedScheduleValue_nonneg Js (alg.sched Js)

theorem weightedAlgValue_le_weightedOptValue (alg : WeightedOnlineAlgorithm)
    (Js : List WeightedJob) :
    weightedAlgValue alg Js ≤ weightedOptValue Js :=
  weightedScheduleValue_le_weightedOptValue (alg.valid Js)

/-- Asymptotic competitive ratio bound (`main.tex:65`): `alg` achieves asymptotic competitive
ratio at least `c` on `t`-advance-notice proportional instances if
`liminf_{Opt(J) → ∞} Alg(J) / Opt(J) ≥ c`, i.e., for every `ε > 0` there exists `M` such that
`(c - ε) * Opt(J) ≤ Alg(J)` whenever `Opt(J) ≥ M`. -/
def AchievesCompetitiveRatio (alg : OnlineAlgorithm) (t c : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ Js : List Job,
    AllAdvanceNotice t Js → M ≤ optValue Js →
    (c - ε) * optValue Js ≤ algValue alg Js

theorem achievesCompetitiveRatio_iff {alg : OnlineAlgorithm} {t c : ℝ} :
    AchievesCompetitiveRatio alg t c ↔
      ∀ ε > 0, ∃ M : ℝ, ∀ Js : List Job,
        AllAdvanceNotice t Js → M ≤ optValue Js →
        (c - ε) * optValue Js ≤ algValue alg Js := by
  rfl

/-- Equivalence with the quotient form `c - ε ≤ Alg(J) / Opt(J)` for `Opt(J) ≥ M > 0`,
avoiding `0 / 0` division artifacts. -/
theorem achievesCompetitiveRatio_iff_div {alg : OnlineAlgorithm} {t c : ℝ} :
    AchievesCompetitiveRatio alg t c ↔
      ∀ ε > 0, ∃ M > 0, ∀ Js : List Job,
        AllAdvanceNotice t Js → M ≤ optValue Js →
        c - ε ≤ algValue alg Js / optValue Js := by
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨M, hM⟩
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun Js hadv hopt ↦ ?_⟩
    have hpos : 0 < optValue Js :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hopt
    rw [le_div_iff₀ hpos]
    exact hM Js hadv (le_trans (le_max_left _ _) hopt)
  · intro h ε hε
    rcases h ε hε with ⟨M, hMpos, hM⟩
    refine ⟨M, fun Js hadv hopt ↦ ?_⟩
    have hpos : 0 < optValue Js := lt_of_lt_of_le hMpos hopt
    exact (le_div_iff₀ hpos).mp (hM Js hadv hopt)

theorem AchievesCompetitiveRatio.of_strict_bound {alg : OnlineAlgorithm} {t c : ℝ}
    (h : ∀ Js : List Job, AllAdvanceNotice t Js → c * optValue Js ≤ algValue alg Js) :
    AchievesCompetitiveRatio alg t c := by
  intro ε hε
  refine ⟨0, fun Js hadv _ ↦ ?_⟩
  have hopt : 0 ≤ optValue Js := optValue_nonneg Js
  have h1 : (c - ε) * optValue Js ≤ c * optValue Js := by nlinarith
  exact le_trans h1 (h Js hadv)

/-- Definition 3.1 (`f-related`, `main.tex:337-340`): a weighted job sequence `Js` is `f`-related
if every job `J ∈ Js` satisfies `J.w = f J.p`. -/
def IsFRelated (f : ℝ → ℝ) (Js : List WeightedJob) : Prop :=
  ∀ J ∈ Js, J.w = f J.p

theorem isFRelated_iff {f : ℝ → ℝ} {Js : List WeightedJob} :
    IsFRelated f Js ↔ ∀ J ∈ Js, J.w = f J.p := by
  rfl

/-- Definition 3.2 (`C-benevolent`, `main.tex:344-351`, adapted from Woeginger 1994):
- (C1) `f 0 = 0` and `∀ p > 0, 0 < f p`,
- (C2) `0 < ε ≤ p₁ ≤ p₂ → f p₁ + f p₂ ≤ f (p₁ - ε) + f (p₂ + ε)`,
- (C3) `f` is strictly increasing on `(0, ∞)`. -/
def IsCBenevolent (f : ℝ → ℝ) : Prop :=
  (f 0 = 0 ∧ ∀ p > 0, 0 < f p) ∧
  (∀ ε p₁ p₂ : ℝ, 0 < ε → ε ≤ p₁ → p₁ ≤ p₂ → f p₁ + f p₂ ≤ f (p₁ - ε) + f (p₂ + ε)) ∧
  (∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < p₂ → f p₁ < f p₂)

theorem isCBenevolent_iff {f : ℝ → ℝ} :
    IsCBenevolent f ↔
      (f 0 = 0 ∧ ∀ p > 0, 0 < f p) ∧
      (∀ ε p₁ p₂ : ℝ, 0 < ε → ε ≤ p₁ → p₁ ≤ p₂ → f p₁ + f p₂ ≤ f (p₁ - ε) + f (p₂ + ε)) ∧
      (∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < p₂ → f p₁ < f p₂) := by
  rfl

theorem IsCBenevolent.nonneg {f : ℝ → ℝ} (hf : IsCBenevolent f) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ f p := by
  rcases eq_or_lt_of_le hp with rfl | hpos
  · exact le_of_eq hf.1.1.symm
  · exact le_of_lt (hf.1.2 p hpos)

/-- Definition 3.3 (`unweighted`, `main.tex:376-378`): a weighted job sequence is unweighted if it
is `f`-related with the constant function `f(x) = 1`. -/
def IsUnweighted (Js : List WeightedJob) : Prop :=
  IsFRelated (fun _ ↦ 1) Js

theorem isUnweighted_iff {Js : List WeightedJob} :
    IsUnweighted Js ↔ ∀ J ∈ Js, J.w = 1 := by
  rfl

/-- Asymptotic competitive ratio bound for `f`-related `t`-advance-notice weighted instances. -/
def AchievesWeightedCompetitiveRatio (alg : WeightedOnlineAlgorithm) (f : ℝ → ℝ)
    (t c : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ Js : List WeightedJob,
    AllWeightedAdvanceNotice t Js → IsFRelated f Js → M ≤ weightedOptValue Js →
    (c - ε) * weightedOptValue Js ≤ weightedAlgValue alg Js

theorem achievesWeightedCompetitiveRatio_iff {alg : WeightedOnlineAlgorithm} {f : ℝ → ℝ}
    {t c : ℝ} :
    AchievesWeightedCompetitiveRatio alg f t c ↔
      ∀ ε > 0, ∃ M : ℝ, ∀ Js : List WeightedJob,
        AllWeightedAdvanceNotice t Js → IsFRelated f Js → M ≤ weightedOptValue Js →
        (c - ε) * weightedOptValue Js ≤ weightedAlgValue alg Js := by
  rfl

theorem achievesWeightedCompetitiveRatio_iff_div {alg : WeightedOnlineAlgorithm} {f : ℝ → ℝ}
    {t c : ℝ} :
    AchievesWeightedCompetitiveRatio alg f t c ↔
      ∀ ε > 0, ∃ M > 0, ∀ Js : List WeightedJob,
        AllWeightedAdvanceNotice t Js → IsFRelated f Js → M ≤ weightedOptValue Js →
        c - ε ≤ weightedAlgValue alg Js / weightedOptValue Js := by
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨M, hM⟩
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun Js hadv hf hopt ↦ ?_⟩
    have hpos : 0 < weightedOptValue Js :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hopt
    rw [le_div_iff₀ hpos]
    exact hM Js hadv hf (le_trans (le_max_left _ _) hopt)
  · intro h ε hε
    rcases h ε hε with ⟨M, hMpos, hM⟩
    refine ⟨M, fun Js hadv hf hopt ↦ ?_⟩
    have hpos : 0 < weightedOptValue Js := lt_of_lt_of_le hMpos hopt
    exact (le_div_iff₀ hpos).mp (hM Js hadv hf hopt)

end Papers.arxiv_2511_16023
