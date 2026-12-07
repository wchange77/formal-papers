module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Joshi, "Global Predecessor Indexing:
   Avoiding Binary Search in Weighted Job Scheduling", arXiv:2506.22922,
   https://arxiv.org/abs/2506.22922. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Image

/-!
# Weighted Job Scheduling: Core Definitions and Orderings

This module defines the Weighted Job Scheduling (WJS) problem and the end-time and start-time
orderings used in Global Predecessor Indexing (GPI), following Sections 2.1, 3.1, and 3.2 of
Amit Joshi, *Global Predecessor Indexing: Avoiding Binary Search in Weighted Job Scheduling*
(`arXiv:2506.22922`).

## Main definitions

* `Papers.arxiv_2506_22922.Job`: a job interval `(startTime, endTime, weight)` over a time type
  `τ` and a weight type `W`.
* `Papers.arxiv_2506_22922.Job.Valid`: positive-duration interval condition `startTime < endTime`.
* `Papers.arxiv_2506_22922.Job.Compatible`: pairwise non-overlapping condition
  `j₁.endTime ≤ j₂.startTime ∨ j₂.endTime ≤ j₁.startTime` (`main.tex`, Section 2.1).
* `Papers.arxiv_2506_22922.IsCompatibleSchedule`: a finite subset of job indices whose jobs are
  pairwise compatible.
* `Papers.arxiv_2506_22922.scheduleWeight`, `Papers.arxiv_2506_22922.IsOptimalWeight`: total
  weight of a schedule and the `IsGreatest` optimality specification.
* `Papers.arxiv_2506_22922.ExpandedJob`: job state expanded with its end-order index
  (`main.tex`, Section 3.1).
* `Papers.arxiv_2506_22922.IsEndOrdered`, `Papers.arxiv_2506_22922.IsStartOrderPerm`:
  sortedness predicates for `end_ordered` and `start_ordered` (`main.tex`, Sections 3.1–3.2).
* `Papers.arxiv_2506_22922.IsPredecessor`: 1-based predecessor specification `p(i)` returning
  the largest 1-based index `k < i + 1` with `e_k ≤ s_i`, or `0` if none exists.

## Main results

* `Papers.arxiv_2506_22922.Job.compatible_iff_min_end_le_max_start`: equivalence between job
  compatibility and `min e₁ e₂ ≤ max s₁ s₂` for positive-duration jobs.
* `Papers.arxiv_2506_22922.isOptimalWeight_comp_equiv`: reordering jobs by any permutation
  preserves the optimal schedule weight (`main.tex`, Section 3.1).
* `Papers.arxiv_2506_22922.IsPredecessor.unique`: uniqueness of the predecessor index `p(i)`.
* `Papers.arxiv_2506_22922.IsPredecessor.endTime_le_startTime_iff`: for end-ordered valid jobs,
  `e_m ≤ s_i ↔ m < p(i)`.
* `Papers.arxiv_2506_22922.isEndOrdered_endOrderedJobs` and
  `Papers.arxiv_2506_22922.isStartOrderPerm_startOrderPerm`: canonical end-order and
  start-order permutations via `Tuple.sort`.
-/

public section

namespace Papers.arxiv_2506_22922

universe u v

/-- A weighted job with start time `startTime`, end time `endTime`, and weight `weight`
(`main.tex`, Section 2.1). -/
@[ext]
structure Job (τ : Type u) (W : Type v) where
  /-- Start time `s_i` of the job interval. -/
  startTime : τ
  /-- End time `e_i` of the job interval. -/
  endTime : τ
  /-- Weight (value) `w_i` gained by scheduling the job. -/
  weight : W

namespace Job

variable {τ : Type u} {W : Type v}

/-- A job is valid (non-degenerate) when its interval has positive duration `startTime < endTime`.
This is the standard Weighted Job Scheduling convention (Kleinberg–Tardos, Section 6.1). -/
def Valid [LT τ] (j : Job τ W) : Prop :=
  j.startTime < j.endTime

/-- `Job.Valid` holds iff `startTime < endTime`. -/
theorem valid_iff [LT τ] (j : Job τ W) : j.Valid ↔ j.startTime < j.endTime := by
  rfl

instance [LT τ] [DecidableLT τ] (j : Job τ W) : Decidable j.Valid :=
  decidable_of_iff (j.startTime < j.endTime) j.valid_iff.symm

/-- Two jobs are compatible iff their intervals do not overlap:
`j₁.endTime ≤ j₂.startTime ∨ j₂.endTime ≤ j₁.startTime` (`main.tex`, Section 2.1). -/
def Compatible [LE τ] (j₁ j₂ : Job τ W) : Prop :=
  j₁.endTime ≤ j₂.startTime ∨ j₂.endTime ≤ j₁.startTime

/-- `Job.Compatible` holds iff one job ends no later than the other starts. -/
theorem compatible_iff [LE τ] (j₁ j₂ : Job τ W) :
    j₁.Compatible j₂ ↔ j₁.endTime ≤ j₂.startTime ∨ j₂.endTime ≤ j₁.startTime := by
  rfl

instance [LE τ] [DecidableLE τ] (j₁ j₂ : Job τ W) : Decidable (j₁.Compatible j₂) :=
  decidable_of_iff (j₁.endTime ≤ j₂.startTime ∨ j₂.endTime ≤ j₁.startTime)
    (j₁.compatible_iff j₂).symm

/-- Job compatibility is symmetric. -/
theorem Compatible.symm [LE τ] {j₁ j₂ : Job τ W} (h : j₁.Compatible j₂) :
    j₂.Compatible j₁ :=
  h.elim Or.inr Or.inl

/-- A valid (positive-duration) job is never compatible with itself. -/
theorem not_compatible_self [Preorder τ] {j : Job τ W} (hj : j.Valid) :
    ¬ j.Compatible j := by
  intro h
  rcases h with hle | hle <;> exact not_lt_of_ge hle hj

/-- For valid jobs in a linear order, `j₁.Compatible j₂` is equivalent to
`min j₁.endTime j₂.endTime ≤ max j₁.startTime j₂.startTime`, matching the interval-scheduling
compatibility relation in `CslibFrontier.Logics.Propositional.PseudoBoolean.IntervalScheduling`. -/
theorem compatible_iff_min_end_le_max_start [LinearOrder τ] {j₁ j₂ : Job τ W}
    (h₁ : j₁.Valid) (h₂ : j₂.Valid) :
    j₁.Compatible j₂ ↔ min j₁.endTime j₂.endTime ≤ max j₁.startTime j₂.startTime := by
  constructor
  · rintro (h | h)
    · exact (min_le_left _ _).trans (h.trans (le_max_right _ _))
    · exact (min_le_right _ _).trans (h.trans (le_max_left _ _))
  · intro h
    rcases le_total j₁.endTime j₂.endTime with hle | hle
    · rw [min_eq_left hle] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact absurd h1 (not_le.mpr h₁)
      · exact Or.inl h2
    · rw [min_eq_right hle] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact Or.inr h1
      · exact absurd h2 (not_le.mpr h₂)

/-- If `j₁` and `j₂` are valid and `j₁.endTime ≤ j₂.endTime`, then they are compatible iff
`j₁.endTime ≤ j₂.startTime`. -/
theorem compatible_iff_end_le_start_of_end_le [Preorder τ] {j₁ j₂ : Job τ W}
    (h₁ : j₁.Valid) (hend : j₁.endTime ≤ j₂.endTime) :
    j₁.Compatible j₂ ↔ j₁.endTime ≤ j₂.startTime := by
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h₁ (not_lt_of_ge (hend.trans h))
  · exact Or.inl

end Job

section Schedules

variable {τ : Type u} {W : Type v} {n : ℕ}

/-- A finite set `S` of job indices is a compatible schedule when every pair of distinct jobs
in `S` is compatible (`main.tex`, Section 2.1). -/
def IsCompatibleSchedule [LE τ] (jobs : Fin n → Job τ W) (S : Finset (Fin n)) : Prop :=
  (S : Set (Fin n)).Pairwise fun i k ↦ (jobs i).Compatible (jobs k)

/-- Characterization of `IsCompatibleSchedule` as pairwise job compatibility. -/
theorem isCompatibleSchedule_iff [LE τ] (jobs : Fin n → Job τ W) (S : Finset (Fin n)) :
    IsCompatibleSchedule jobs S ↔
      (S : Set (Fin n)).Pairwise fun i k ↦ (jobs i).Compatible (jobs k) := by
  rfl

/-- The empty set of jobs is always a compatible schedule. -/
@[simp]
theorem isCompatibleSchedule_empty [LE τ] (jobs : Fin n → Job τ W) :
    IsCompatibleSchedule jobs ∅ := by
  simp [IsCompatibleSchedule]

/-- A singleton set of jobs is always a compatible schedule. -/
@[simp]
theorem isCompatibleSchedule_singleton [LE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    IsCompatibleSchedule jobs {i} := by
  simp [IsCompatibleSchedule]

/-- Any subset of a compatible schedule is compatible. -/
theorem IsCompatibleSchedule.subset [LE τ] {jobs : Fin n → Job τ W} {S T : Finset (Fin n)}
    (hT : IsCompatibleSchedule jobs T) (hST : S ⊆ T) :
    IsCompatibleSchedule jobs S :=
  hT.mono (Finset.coe_subset.mpr hST)

/-- Inserting a job `i` that is compatible with every job in `S` preserves schedule
compatibility. -/
theorem IsCompatibleSchedule.insert [LE τ] {jobs : Fin n → Job τ W} {S : Finset (Fin n)}
    {i : Fin n} (hS : IsCompatibleSchedule jobs S)
    (hi : ∀ j ∈ S, j ≠ i → (jobs j).Compatible (jobs i)) :
    IsCompatibleSchedule jobs (insert i S) := by
  intro a ha b hb hab
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact (hi b hb hab.symm).symm
  · exact hi a ha hab
  · exact hS ha hb hab

/-- Total weight of a subset `S` of jobs (`main.tex`, Section 2.1). -/
def scheduleWeight [AddCommMonoid W] (jobs : Fin n → Job τ W) (S : Finset (Fin n)) : W :=
  ∑ i ∈ S, (jobs i).weight

/-- The weight of the empty schedule is `0`. -/
@[simp]
theorem scheduleWeight_empty [AddCommMonoid W] (jobs : Fin n → Job τ W) :
    scheduleWeight jobs ∅ = 0 :=
  Finset.sum_empty

/-- The weight of a singleton schedule `{i}` is `(jobs i).weight`. -/
@[simp]
theorem scheduleWeight_singleton [AddCommMonoid W] (jobs : Fin n → Job τ W) (i : Fin n) :
    scheduleWeight jobs {i} = (jobs i).weight :=
  Finset.sum_singleton _ _

/-- Inserting a fresh job adds its weight to the schedule weight. -/
theorem scheduleWeight_insert [AddCommMonoid W] (jobs : Fin n → Job τ W) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) :
    scheduleWeight jobs (insert i S) = (jobs i).weight + scheduleWeight jobs S :=
  Finset.sum_insert hi

/-- `v` is the optimal weight for the Weighted Job Scheduling instance `jobs` iff it is the
greatest weight achieved by a compatible schedule (`main.tex`, Section 2.1). -/
def IsOptimalWeight [LE τ] [AddCommMonoid W] [LinearOrder W]
    (jobs : Fin n → Job τ W) (v : W) : Prop :=
  IsGreatest (scheduleWeight jobs '' {S : Finset (Fin n) | IsCompatibleSchedule jobs S}) v

/-- Characterization of `IsOptimalWeight` via `IsGreatest`. -/
theorem isOptimalWeight_iff [LE τ] [AddCommMonoid W] [LinearOrder W]
    (jobs : Fin n → Job τ W) (v : W) :
    IsOptimalWeight jobs v ↔
      IsGreatest (scheduleWeight jobs '' {S : Finset (Fin n) | IsCompatibleSchedule jobs S}) v := by
  rfl

/-- `scheduleWeight` equals the sum of job weights over `S`. -/
theorem scheduleWeight_eq_sum [AddCommMonoid W] (jobs : Fin n → Job τ W) (S : Finset (Fin n)) :
    scheduleWeight jobs S = ∑ i ∈ S, (jobs i).weight := by
  rfl

/-- Reindexing a schedule along a permutation preserves compatibility. -/
theorem isCompatibleSchedule_comp_equiv [LE τ] (jobs : Fin n → Job τ W)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    IsCompatibleSchedule (jobs ∘ σ) S ↔ IsCompatibleSchedule jobs (S.map σ.toEmbedding) := by
  constructor
  · intro hS a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at ha hb
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb with ⟨j, hj, rfl⟩
    exact hS hi hj fun hij ↦ hab (congrArg σ hij)
  · intro hS i hi j hj hij
    exact hS (Finset.mem_map_of_mem σ.toEmbedding hi)
      (Finset.mem_map_of_mem σ.toEmbedding hj) (σ.injective.ne hij)

/-- Reindexing a schedule along a permutation preserves its total weight. -/
theorem scheduleWeight_comp_equiv [AddCommMonoid W] (jobs : Fin n → Job τ W)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    scheduleWeight (jobs ∘ σ) S = scheduleWeight jobs (S.map σ.toEmbedding) := by
  simp only [scheduleWeight, Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply]

/-- Reordering the input jobs by any permutation `σ` preserves the optimal schedule weight
(`main.tex`, Section 3.1: "As we are reordering, the initial ordering may be discarded"). -/
theorem isOptimalWeight_comp_equiv [LE τ] [AddCommMonoid W] [LinearOrder W]
    (jobs : Fin n → Job τ W) (σ : Equiv.Perm (Fin n)) (v : W) :
    IsOptimalWeight (jobs ∘ σ) v ↔ IsOptimalWeight jobs v := by
  suffices h :
      (scheduleWeight (jobs ∘ σ) '' {S : Finset (Fin n) | IsCompatibleSchedule (jobs ∘ σ) S}) =
      (scheduleWeight jobs '' {S : Finset (Fin n) | IsCompatibleSchedule jobs S}) by
    simp only [IsOptimalWeight, h]
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.map σ.toEmbedding, (isCompatibleSchedule_comp_equiv jobs σ S).mp hS,
      (scheduleWeight_comp_equiv jobs σ S).symm⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [isCompatibleSchedule_comp_equiv]
      convert hT using 1
      ext x
      simp
    · rw [scheduleWeight_comp_equiv]
      congr 1
      ext x
      simp

end Schedules

section Orderings

variable {τ : Type u} {W : Type v} {n : ℕ}

/-- A job expanded with its end-order index (`main.tex`, Section 3.1:
`j_i ← (s_i, e_i, w_i, i)`). -/
@[ext]
structure ExpandedJob (τ : Type u) (W : Type v) (n : ℕ) where
  /-- The underlying job `(s_i, e_i, w_i)`. -/
  job : Job τ W
  /-- The job's index in the end-time ordering. -/
  endOrder : Fin n

/-- Phase 1 job state expansion appending each job's end-order index (`main.tex`, Section 3.1). -/
def expandWithEndOrder (jobs : Fin n → Job τ W) : Fin n → ExpandedJob τ W n :=
  fun i ↦ ⟨jobs i, i⟩

/-- The `endOrder` field of `expandWithEndOrder jobs i` is `i`. -/
@[simp]
theorem expandWithEndOrder_endOrder (jobs : Fin n → Job τ W) (i : Fin n) :
    (expandWithEndOrder jobs i).endOrder = i := by
  rfl

/-- The underlying job of `expandWithEndOrder jobs i` is `jobs i`. -/
@[simp]
theorem expandWithEndOrder_job (jobs : Fin n → Job τ W) (i : Fin n) :
    (expandWithEndOrder jobs i).job = jobs i := by
  rfl

/-- `jobs` is sorted by nondecreasing end time: `∀ i ≤ k, e_i ≤ e_k`
(`main.tex`, Section 3.1). -/
def IsEndOrdered [Preorder τ] (jobs : Fin n → Job τ W) : Prop :=
  Monotone fun i ↦ (jobs i).endTime

/-- Semantic monotonicity accessor for `IsEndOrdered`. -/
theorem IsEndOrdered.endTime_le [Preorder τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) {i j : Fin n} (hij : i ≤ j) :
    (jobs i).endTime ≤ (jobs j).endTime :=
  hord hij

/-- Construct `IsEndOrdered` from monotonicity of `endTime`. -/
theorem isEndOrdered_iff [Preorder τ] (jobs : Fin n → Job τ W) :
    IsEndOrdered jobs ↔ Monotone fun i ↦ (jobs i).endTime := by
  rfl

/-- `π` is a start-order permutation of `jobs` when `i ↦ s_{π(i)}` is nondecreasing
(`main.tex`, Section 3.2: `∀ i < n, s_{π(i)} ≤ s_{π(i+1)}`). -/
def IsStartOrderPerm [Preorder τ] (jobs : Fin n → Job τ W) (π : Equiv.Perm (Fin n)) : Prop :=
  Monotone fun i ↦ (jobs (π i)).startTime

/-- Semantic monotonicity accessor for `IsStartOrderPerm`. -/
theorem IsStartOrderPerm.startTime_le [Preorder τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hstart : IsStartOrderPerm jobs π) {i j : Fin n} (hij : i ≤ j) :
    (jobs (π i)).startTime ≤ (jobs (π j)).startTime :=
  hstart hij

/-- Characterization of `IsStartOrderPerm` via `Monotone`. -/
theorem isStartOrderPerm_iff [Preorder τ] (jobs : Fin n → Job τ W) (π : Equiv.Perm (Fin n)) :
    IsStartOrderPerm jobs π ↔ Monotone fun i ↦ (jobs (π i)).startTime := by
  rfl

/-- Canonical end-order permutation of `jobs` using `Tuple.sort` (`main.tex`, Section 3.1). -/
def endOrderPerm [LinearOrder τ] (jobs : Fin n → Job τ W) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i ↦ (jobs i).endTime

/-- Jobs reordered by nondecreasing end time (`end_ordered`, `main.tex`, Section 3.1). -/
def endOrderedJobs [LinearOrder τ] (jobs : Fin n → Job τ W) : Fin n → Job τ W :=
  jobs ∘ endOrderPerm jobs

/-- `endOrderedJobs jobs` is sorted by nondecreasing end time. -/
theorem isEndOrdered_endOrderedJobs [LinearOrder τ] (jobs : Fin n → Job τ W) :
    IsEndOrdered (endOrderedJobs jobs) :=
  Tuple.monotone_sort fun i ↦ (jobs i).endTime

/-- Canonical start-order permutation `π` mapping start-order to end-order via `Tuple.sort`
(`main.tex`, Section 3.2). -/
def startOrderPerm [LinearOrder τ] (jobs : Fin n → Job τ W) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i ↦ (jobs i).startTime

/-- The `start_ordered` array of expanded jobs sorted by increasing start time
(`main.tex`, Section 3.2: `[j_{π(1)}, ..., j_{π(n)}]`). -/
def startOrderedExpanded [LinearOrder τ] (jobs : Fin n → Job τ W) : Fin n → ExpandedJob τ W n :=
  fun i ↦ expandWithEndOrder jobs (startOrderPerm jobs i)

/-- `startOrderPerm jobs` is a valid start-order permutation. -/
theorem isStartOrderPerm_startOrderPerm [LinearOrder τ] (jobs : Fin n → Job τ W) :
    IsStartOrderPerm jobs (startOrderPerm jobs) :=
  Tuple.monotone_sort fun i ↦ (jobs i).startTime

/-- The fourth component (`endOrder`) of the `i`-th element of `startOrderedExpanded` recovers
`π(i)` (`main.tex`, Section 3.2). -/
@[simp]
theorem startOrderedExpanded_endOrder [LinearOrder τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    (startOrderedExpanded jobs i).endOrder = startOrderPerm jobs i := by
  rfl

end Orderings

section PredecessorSpec

variable {τ : Type u} {W : Type v} {n : ℕ}

/-- Specification of the 1-based predecessor index `p(i) ∈ {0, ..., n}` of job `i : Fin n`
(which is job `i.val + 1` in 1-based numbering; `main.tex`, Section 2.1, Algorithm 1 line 80,
Algorithm 2 line 218):
- `k ≤ i.val`, so when `k ≥ 1` the job `⟨k - 1, _⟩` precedes `i` in end-order;
- if `k = 0`, no job `m < i` satisfies `e_m ≤ s_i`;
- if `k ≥ 1`, `⟨k - 1, _⟩` is the largest index `< i` satisfying `e_m ≤ s_i`. -/
def IsPredecessor [LE τ] (jobs : Fin n → Job τ W) (i : Fin n) (k : ℕ) : Prop :=
  k ≤ i.val ∧
  (0 < k → ∀ hkn : k - 1 < n, (jobs ⟨k - 1, hkn⟩).endTime ≤ (jobs i).startTime) ∧
  (∀ m : Fin n, k ≤ m.val → m.val < i.val → ¬ (jobs m).endTime ≤ (jobs i).startTime)

/-- Semantic bound: a predecessor index `k` of `i` satisfies `k ≤ i.val`. -/
theorem IsPredecessor.le_val [LE τ] {jobs : Fin n → Job τ W} {i : Fin n} {k : ℕ}
    (hk : IsPredecessor jobs i k) : k ≤ i.val :=
  hk.1

/-- Semantic compatibility accessor: if `k > 0` is the predecessor of `i`, then job `k - 1`
ends no later than job `i` starts. -/
theorem IsPredecessor.endTime_pred_le [LE τ] {jobs : Fin n → Job τ W} {i : Fin n} {k : ℕ}
    (hk : IsPredecessor jobs i k) (hpos : 0 < k) (hkn : k - 1 < n) :
    (jobs ⟨k - 1, hkn⟩).endTime ≤ (jobs i).startTime :=
  hk.2.1 hpos hkn

/-- Semantic maximality accessor: no job `m` with `k ≤ m < i` ends at or before `s_i`. -/
theorem IsPredecessor.not_endTime_le [LE τ] {jobs : Fin n → Job τ W} {i : Fin n} {k : ℕ}
    (hk : IsPredecessor jobs i k) {m : Fin n} (hkm : k ≤ m.val) (hmi : m.val < i.val) :
    ¬ (jobs m).endTime ≤ (jobs i).startTime :=
  hk.2.2 m hkm hmi

/-- Characterization of `IsPredecessor` for end-ordered jobs: `k` is the exact split point in
`[0, i.val]` where `e_m ≤ s_i` holds on `[0, k)` and fails on `[k, i.val)`. -/
theorem isPredecessor_iff_split [Preorder τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) (i : Fin n) (k : ℕ) :
    IsPredecessor jobs i k ↔
      k ≤ i.val ∧
      (∀ m : Fin n, m.val < k → (jobs m).endTime ≤ (jobs i).startTime) ∧
      (∀ m : Fin n, k ≤ m.val → m.val < i.val → ¬ (jobs m).endTime ≤ (jobs i).startTime) := by
  have hi : i.val < n := i.isLt
  constructor
  · rintro ⟨hk, hle, hgt⟩
    refine ⟨hk, fun m hm ↦ ?_, hgt⟩
    have hpos : 0 < k := by omega
    have hkn : k - 1 < n := by omega
    have hmk : m ≤ ⟨k - 1, hkn⟩ := Fin.mk_le_mk.mpr (by omega)
    exact (hord hmk).trans (hle hpos hkn)
  · rintro ⟨hk, hle, hgt⟩
    exact ⟨hk, fun hpos hkn ↦ hle ⟨k - 1, hkn⟩ (by dsimp; omega), hgt⟩

/-- The predecessor index `p(i)` is uniquely determined by `IsPredecessor`. -/
theorem IsPredecessor.unique [LE τ] {jobs : Fin n → Job τ W} {i : Fin n} {k₁ k₂ : ℕ}
    (h₁ : IsPredecessor jobs i k₁) (h₂ : IsPredecessor jobs i k₂) :
    k₁ = k₂ := by
  have hi : i.val < n := i.isLt
  have hk₁ : k₁ ≤ i.val := h₁.1
  have hk₂ : k₂ ≤ i.val := h₂.1
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hpos : 0 < k₂ := by omega
    have hkn : k₂ - 1 < n := by omega
    exact absurd (h₂.2.1 hpos hkn) (h₁.2.2 ⟨k₂ - 1, hkn⟩ (by dsimp; omega) (by dsimp; omega))
  · exact heq
  · have hpos : 0 < k₁ := by omega
    have hkn : k₁ - 1 < n := by omega
    exact absurd (h₁.2.1 hpos hkn) (h₂.2.2 ⟨k₁ - 1, hkn⟩ (by dsimp; omega) (by dsimp; omega))

/-- For end-ordered jobs, `IsPredecessor jobs i k` implies `e_m ≤ s_i` for every `m < k`. -/
theorem IsPredecessor.endTime_le_of_lt [Preorder τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) {i : Fin n} {k : ℕ} (hk : IsPredecessor jobs i k)
    {m : Fin n} (hm : m.val < k) :
    (jobs m).endTime ≤ (jobs i).startTime :=
  ((isPredecessor_iff_split hord i k).mp hk).2.1 m hm

/-- For end-ordered valid jobs, `e_m ≤ s_i` holds iff `m.val < k`, where `k = p(i)`.
In particular, any job `m` ending at or before `s_i` automatically satisfies `m < i`. -/
theorem IsPredecessor.endTime_le_startTime_iff [Preorder τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid) {i : Fin n} {k : ℕ}
    (hk : IsPredecessor jobs i k) (m : Fin n) :
    (jobs m).endTime ≤ (jobs i).startTime ↔ m.val < k := by
  constructor
  · intro hm
    by_contra hge
    have hkm : k ≤ m.val := Nat.le_of_not_lt hge
    rcases lt_or_ge m.val i.val with hmi | him
    · exact hk.2.2 m hkm hmi hm
    · have hei : (jobs i).endTime ≤ (jobs m).endTime := hord (Fin.mk_le_mk.mpr him)
      exact not_lt_of_ge (hei.trans hm) (hval i)
  · exact hk.endTime_le_of_lt hord

/-- For end-ordered valid jobs, `IsPredecessor jobs i k` is equivalent to `k` being the
global split point across all `Fin n` (without restricting to `m < i`). -/
theorem isPredecessor_iff_global_split [Preorder τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid) (i : Fin n) (k : ℕ) :
    IsPredecessor jobs i k ↔
      k ≤ n ∧
      (∀ m : Fin n, m.val < k → (jobs m).endTime ≤ (jobs i).startTime) ∧
      (∀ m : Fin n, k ≤ m.val → ¬ (jobs m).endTime ≤ (jobs i).startTime) := by
  constructor
  · intro hk
    refine ⟨hk.1.trans i.isLt.le, fun m hm ↦ (hk.endTime_le_startTime_iff hord hval m).mpr hm,
      fun m hm hle ↦ ?_⟩
    have := (hk.endTime_le_startTime_iff hord hval m).mp hle
    omega
  · rintro ⟨hkn, hle, hgt⟩
    have hki : k ≤ i.val := by
      by_contra hlt
      have him : i.val < k := Nat.lt_of_not_ge hlt
      exact not_lt_of_ge (hle i him) (hval i)
    exact (isPredecessor_iff_split hord i k).mpr
      ⟨hki, hle, fun m hkm _ ↦ hgt m hkm⟩

end PredecessorSpec

end Papers.arxiv_2506_22922
