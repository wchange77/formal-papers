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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2506_22922.Defs
public import Papers.arxiv_2506_22922.DynamicProgramming
public import Papers.arxiv_2506_22922.LinearSort
public import Papers.arxiv_2506_22922.Predecessors

import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked Example (Figure 1, Tables 1–2), Non-Vacuity Witnesses, and Sharpness

This module formalizes the concrete 5-job example from Figure 1 (`main.tex`, lines 132–176),
Table 1 (`main.tex`, lines 183–196), and Table 2 (`main.tex`, lines 242–255) of
`arXiv:2506.22922`, provides unconditional non-degenerate intended-domain joint-hypothesis
witnesses for the main theorems (including linear-time Counting Sort and LSD Radix Sort GPI and
parallel segment partitioning), and proves sharpness of the positive-duration hypothesis
`Job.Valid` (`s_i < e_i`).

## Main definitions

* `Papers.arxiv_2506_22922.fig1Jobs`: the 5 rational job intervals of Figure 1 equipped with
  non-trivial weights `[3, 5, 6, 12, 7]`.
* `Papers.arxiv_2506_22922.fig1Pi`: the start-to-end permutation `π` of Table 1
  (`1 ↦ 4, 2 ↦ 1, 3 ↦ 2, 4 ↦ 3, 5 ↦ 5` in 1-based indexing).
* `Papers.arxiv_2506_22922.boundedUnsortedJobs`: an unsorted 5-job instance over `Fin (10 ^ 2)`
  witnessing the Counting Sort and LSD Radix Sort GPI theorems.

## Main results

* `Papers.arxiv_2506_22922.fig1Jobs_table2_predecessors`: Algorithm 2 reproduces Table 2
  (`[0, 1, 1, 0, 3]`) on `fig1Jobs` and `fig1Pi`.
* `Papers.arxiv_2506_22922.fig1Jobs_gpi_witness`: joint non-vacuity and exact optimality
  (`opt = 16`, achieved by `{j₁, j₃, j₅}`) on Figure 1.
* `Papers.arxiv_2506_22922.boundedUnsortedJobs_linear_gpi_witness`: joint non-vacuity for
  Counting Sort and LSD Radix Sort GPI on an unsorted 5-job instance.
* `Papers.arxiv_2506_22922.fig1Jobs_parallel_witness`: 2-thread parallel partition witness on
  Figure 1.
* `Papers.arxiv_2506_22922.zero_length_job_sharpness`: proves that relaxing `s_i < e_i` to
  `s_i ≤ e_i` causes Algorithm 2's backward scan to assign an invalid self-predecessor `p[0] = 1`
  and breaks predecessor monotonicity `p(π(0)) ≤ p(π(1))`.
-/

public section

namespace Papers.arxiv_2506_22922

section Figure1Example

/-- The 5 end-ordered job intervals from Figure 1 (`main.tex`, lines 145–151):
- `j₁`: `[0.5, 2]` (index `0`, weight `3`)
- `j₂`: `[3, 6]` (index `1`, weight `5`)
- `j₃`: `[5, 6.5]` (index `2`, weight `6`)
- `j₄`: `[0, 9]` (index `3`, weight `12`)
- `j₅`: `[7, 9]` (index `4`, weight `7`) -/
def fig1Jobs : Fin 5 → Job ℚ ℕ
  | ⟨0, _⟩ => ⟨1 / 2, 2, 3⟩
  | ⟨1, _⟩ => ⟨3, 6, 5⟩
  | ⟨2, _⟩ => ⟨5, 13 / 2, 6⟩
  | ⟨3, _⟩ => ⟨0, 9, 12⟩
  | ⟨4, _⟩ => ⟨7, 9, 7⟩

/-- All 5 jobs of Figure 1 have strictly positive duration `s_i < e_i`. -/
theorem fig1Jobs_valid : ∀ j : Fin 5, (fig1Jobs j).Valid := by
  intro j
  rw [Job.valid_iff]
  fin_cases j <;> norm_num [fig1Jobs]

/-- Figure 1's jobs are sorted by nondecreasing end time `[2, 6, 6.5, 9, 9]`. -/
theorem fig1Jobs_isEndOrdered : IsEndOrdered fig1Jobs := by
  rw [isEndOrdered_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [fig1Jobs] <;> norm_num

/-- Table 1 permutation `π` (`main.tex`, lines 183–196) mapping 0-based start-order to
0-based end-order (`0 ↦ 3, 1 ↦ 0, 2 ↦ 1, 3 ↦ 2, 4 ↦ 4`; 1-based: `1 ↦ 4, 2 ↦ 1, 3 ↦ 2, 4 ↦ 3,
5 ↦ 5`). -/
def fig1Pi : Equiv.Perm (Fin 5) where
  toFun
    | ⟨0, _⟩ => ⟨3, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
    | ⟨4, _⟩ => ⟨4, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨0, by omega⟩
    | ⟨4, _⟩ => ⟨4, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `fig1Pi` sorts Figure 1's jobs by increasing start time `[0, 0.5, 3, 5, 7]`. -/
theorem fig1Pi_isStartOrderPerm : IsStartOrderPerm fig1Jobs fig1Pi := by
  rw [isStartOrderPerm_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [fig1Jobs, fig1Pi] <;> norm_num

/-- Helper proving `findPredecessor fig1Jobs i = k` via the split characterization. -/
private lemma fig1Jobs_findPredecessor_eq (i : Fin 5) (k : ℕ)
    (hk : k ≤ i.val)
    (hle : ∀ m : Fin 5, m.val < k → (fig1Jobs m).endTime ≤ (fig1Jobs i).startTime)
    (hgt : ∀ m : Fin 5, k ≤ m.val → m.val < i.val →
      ¬ (fig1Jobs m).endTime ≤ (fig1Jobs i).startTime) :
    findPredecessor fig1Jobs i = k :=
  ((isPredecessor_iff_eq_findPredecessor fig1Jobs_isEndOrdered i k).mp
    ((isPredecessor_iff_split fig1Jobs_isEndOrdered i k).mpr ⟨hk, hle, hgt⟩)).symm

/-- **Table 2 Verification (`main.tex`, lines 242–255)**: Algorithm 2 (`computePredecessorsM`)
computes the exact predecessor table `p = [0, 1, 1, 0, 3]` on Figure 1. -/
theorem fig1Jobs_table2_predecessors :
    let p := (computePredecessorsM fig1Jobs fig1Pi).ret
    p[0] = 0 ∧ p[1] = 1 ∧ p[2] = 1 ∧ p[3] = 0 ∧ p[4] = 3 := by
  have hc := fun j ↦ computePredecessorsM_correct fig1Jobs_isEndOrdered fig1Jobs_valid
    fig1Pi_isStartOrderPerm j
  have h0 : findPredecessor fig1Jobs ⟨0, by omega⟩ = 0 :=
    fig1Jobs_findPredecessor_eq ⟨0, by omega⟩ 0 (by decide)
      (fun m hm ↦ by omega) (fun m _ hmi ↦ by dsimp at hmi; omega)
  have h1 : findPredecessor fig1Jobs ⟨1, by omega⟩ = 1 :=
    fig1Jobs_findPredecessor_eq ⟨1, by omega⟩ 1 (by decide)
      (fun m hm ↦ by fin_cases m <;> simp_all [fig1Jobs]; norm_num)
      (fun m hkm hmi ↦ by dsimp at hmi; omega)
  have h2 : findPredecessor fig1Jobs ⟨2, by omega⟩ = 1 :=
    fig1Jobs_findPredecessor_eq ⟨2, by omega⟩ 1 (by decide)
      (fun m hm ↦ by fin_cases m <;> simp_all [fig1Jobs]; norm_num)
      (fun m hkm hmi ↦ by fin_cases m <;> simp_all [fig1Jobs]; norm_num)
  have h3 : findPredecessor fig1Jobs ⟨3, by omega⟩ = 0 :=
    fig1Jobs_findPredecessor_eq ⟨3, by omega⟩ 0 (by decide)
      (fun m hm ↦ by omega)
      (fun m hkm hmi ↦ by fin_cases m <;> simp_all [fig1Jobs]; norm_num)
  have h4 : findPredecessor fig1Jobs ⟨4, by omega⟩ = 3 :=
    fig1Jobs_findPredecessor_eq ⟨4, by omega⟩ 3 (by decide)
      (fun m hm ↦ by fin_cases m <;> simp_all [fig1Jobs] <;> norm_num)
      (fun m hkm hmi ↦ by fin_cases m <;> simp_all [fig1Jobs]; norm_num)
  exact ⟨(hc ⟨0, by omega⟩).trans h0, (hc ⟨1, by omega⟩).trans h1,
    (hc ⟨2, by omega⟩).trans h2, (hc ⟨3, by omega⟩).trans h3, (hc ⟨4, by omega⟩).trans h4⟩

/-- **Non-Vacuity & Optimality Witness on Figure 1**:
all standing hypotheses of `gpiWJSM_spec` and `gpiWJS_mergeSort_noBS_spec` hold jointly on
`fig1Jobs`, yielding optimal weight `16` (achieved by `{j₁, j₃, j₅}`) and agreeing with
Algorithm 1 (`classicalWJSM`). -/
theorem fig1Jobs_gpi_witness :
    let res := (gpiWJSM (mergeSortSorter ℚ) fig1Jobs).ret
    res.1 = 16 ∧
    IsOptimalWeight fig1Jobs 16 ∧
    IsCompatibleSchedule fig1Jobs res.2.toFinset ∧
    scheduleWeight fig1Jobs res.2.toFinset = 16 ∧
    (classicalWJSM (mergeSortSorter ℚ) fig1Jobs).ret = 16 := by
  obtain ⟨hopt, _, hcompat, hwt⟩ := gpiWJSM_spec (mergeSortSorter ℚ) fig1Jobs_valid
  have heq_cl := gpiWJSM_eq_classicalWJSM (mergeSortSorter ℚ) fig1Jobs_valid
  set pred := (computePredecessorsM fig1Jobs fig1Pi).ret
  have hpred : ∀ i : Fin 5, IsPredecessor fig1Jobs i pred[i.val] :=
    fun i ↦ isPredecessor_computePredecessorsM fig1Jobs_isEndOrdered fig1Jobs_valid
      fig1Pi_isStartOrderPerm i
  have hopt_dp : IsOptimalWeight fig1Jobs (dpTableM fig1Jobs pred).ret[5] :=
    dpTableM_isOptimalWeight fig1Jobs_isEndOrdered fig1Jobs_valid hpred
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ :
      pred[0] = 0 ∧ pred[1] = 1 ∧ pred[2] = 1 ∧ pred[3] = 0 ∧ pred[4] = 3 :=
    fig1Jobs_table2_predecessors
  have hdp0 : (dpTableM fig1Jobs pred).ret[0] = 0 := dpTableM_zero fig1Jobs pred
  have hdp1 : (dpTableM fig1Jobs pred).ret[1] = 3 := by
    rw [dpTableM_succ fig1Jobs pred (by omega) (by omega)]
    simp only [hp0, hdp0, fig1Jobs]
    decide
  have hdp2 : (dpTableM fig1Jobs pred).ret[2] = 8 := by
    rw [dpTableM_succ fig1Jobs pred (by omega) (by omega)]
    simp only [hp1, hdp1, fig1Jobs]
    decide
  have hdp3 : (dpTableM fig1Jobs pred).ret[3] = 9 := by
    rw [dpTableM_succ fig1Jobs pred (by omega) (by omega)]
    simp only [hp2, hdp2, hdp1, fig1Jobs]
    decide
  have hdp4 : (dpTableM fig1Jobs pred).ret[4] = 12 := by
    rw [dpTableM_succ fig1Jobs pred (by omega) (by omega)]
    simp only [hp3, hdp3, hdp0, fig1Jobs]
    decide
  have hdp5 : (dpTableM fig1Jobs pred).ret[5] = 16 := by
    rw [dpTableM_succ fig1Jobs pred (by omega) (by omega)]
    simp only [hp4, hdp4, hdp3, fig1Jobs]
    decide
  rw [hdp5] at hopt_dp
  have hval_eq : (gpiWJSM (mergeSortSorter ℚ) fig1Jobs).ret.1 = 16 :=
    ((isOptimalWeight_iff fig1Jobs _).mp hopt).unique
      ((isOptimalWeight_iff fig1Jobs _).mp hopt_dp)
  exact ⟨hval_eq, hopt_dp, hcompat, hwt.trans hval_eq, heq_cl.symm.trans hval_eq⟩

/-- **2-Thread Parallel Partition Witness** (`main.tex`, Section 3.3, Parallelizability):
splitting Figure 1's start-order into two contiguous segments `[0, 3)` and `[3, 5)` recovers
every job's exact predecessor within the aggregate work bound `2 * (Nat.log 2 5 + 1) + 15`. -/
theorem fig1Jobs_parallel_witness :
    let b : Fin 3 → ℕ := ![0, 3, 5]
    (∀ j : Fin 5, ∃ t : Fin 2,
      b t.castSucc ≤ (fig1Pi.symm j).val ∧ (fig1Pi.symm j).val < b t.succ ∧
      (computePredecessorsSegmentM fig1Jobs fig1Pi (b t.castSucc) (b t.succ)
        (by fin_cases t <;> decide)).ret[j.val] = findPredecessor fig1Jobs j) ∧
    (∑ t : Fin 2,
      (computePredecessorsSegmentM fig1Jobs fig1Pi (b t.castSucc) (b t.succ)
        (by fin_cases t <;> decide)).time) ≤
      2 * (Nat.log 2 5 + 1) + 3 * 5 := by
  let b : Fin 3 → ℕ := ![0, 3, 5]
  have hb_mono : Monotone b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b]
  exact parallel_segments_correct_and_work_le fig1Jobs_isEndOrdered fig1Jobs_valid
    fig1Pi_isStartOrderPerm b rfl rfl hb_mono

end Figure1Example

section LinearSortWitness

/-- Concrete **unsorted** 5-job instance over `Fin (10 ^ 2)` (`= Fin 100`) with non-trivial
overlaps, ties in end times, and scrambled input order (scaled 2× version of Figure 1 in
scrambled order `[j₄, j₅, j₁, j₃, j₂]`). -/
def boundedUnsortedJobs : Fin 5 → Job (Fin (10 ^ 2)) ℕ
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, ⟨18, by decide⟩, 12⟩
  | ⟨1, _⟩ => ⟨⟨14, by decide⟩, ⟨18, by decide⟩, 7⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, ⟨4, by decide⟩, 3⟩
  | ⟨3, _⟩ => ⟨⟨10, by decide⟩, ⟨13, by decide⟩, 6⟩
  | ⟨4, _⟩ => ⟨⟨6, by decide⟩, ⟨12, by decide⟩, 5⟩

/-- All 5 jobs in `boundedUnsortedJobs` satisfy `Job.Valid`. -/
theorem boundedUnsortedJobs_valid : ∀ j : Fin 5, (boundedUnsortedJobs j).Valid := by
  intro j
  rw [Job.valid_iff]
  fin_cases j <;> decide

/-- **Joint Non-Vacuity Witness for Linear-Time GPI (Counting Sort & LSD Radix Sort)**:
both `countingSortSorter (10 ^ 2)` and `radixSortSorter 10 2 (by decide)` satisfy all
hypotheses on the unsorted 5-job instance `boundedUnsortedJobs`, compute the exact same optimal
schedule weight, recover valid compatible schedules achieving it, and obey their linear-time
bounds. -/
theorem boundedUnsortedJobs_linear_gpi_witness :
    let resC := (gpiWJSM (countingSortSorter (10 ^ 2)) boundedUnsortedJobs).ret
    let resR := (gpiWJSM (radixSortSorter 10 2 (by decide)) boundedUnsortedJobs).ret
    IsOptimalWeight boundedUnsortedJobs resC.1 ∧
    resC.1 = resR.1 ∧
    IsCompatibleSchedule boundedUnsortedJobs resC.2.toFinset ∧
    IsCompatibleSchedule boundedUnsortedJobs resR.2.toFinset ∧
    scheduleWeight boundedUnsortedJobs resC.2.toFinset = resC.1 ∧
    scheduleWeight boundedUnsortedJobs resR.2.toFinset = resR.1 ∧
    (gpiWJSM (countingSortSorter (10 ^ 2)) boundedUnsortedJobs).time ≤ 15 * 5 + 6 * 100 + 2 ∧
    (gpiWJSM (radixSortSorter 10 2 (by decide)) boundedUnsortedJobs).time ≤
      (6 * 2 + 9) * 5 + 6 * 2 * 10 + 2 := by
  obtain ⟨hc1, _, hc3, hc4, hc5⟩ := gpiWJS_countingSort_spec boundedUnsortedJobs_valid
  obtain ⟨hr1, _, hr3, hr4, hr5⟩ := gpiWJS_radixSort_spec (b := 10) (d := 2) (by decide)
    boundedUnsortedJobs_valid
  have heq : (gpiWJSM (countingSortSorter (10 ^ 2)) boundedUnsortedJobs).ret.1 =
      (gpiWJSM (radixSortSorter 10 2 (by decide)) boundedUnsortedJobs).ret.1 :=
    ((isOptimalWeight_iff boundedUnsortedJobs _).mp hc1).unique
      ((isOptimalWeight_iff boundedUnsortedJobs _).mp hr1)
  exact ⟨hc1, heq, hc3, hr3, hc4, hr4, hc5, hr5⟩

end LinearSortWitness

section SharpnessWitness

/-- **Sharpness of Positive Job Duration (`Job.Valid`, `s_i < e_i`)**:
relaxing `s_i < e_i` to `s_i ≤ e_i` (allowing zero-length jobs `s_i = e_i`) breaks both:
1. Algorithm 2 (`computePredecessorsM`): on the end-ordered, start-ordered 2-job instance
   `j₀ = (5, 5, 1)`, `j₁ = (6, 7, 1)`, `computePredecessorsM` assigns `p[0] = 1` (a self-
   predecessor violating `IsPredecessor`, since `1 ≰ 0`);
2. Predecessor monotonicity (`main.tex`, line 277): on the end-ordered 2-job instance
   `j₀ = (5, 5, 1)`, `j₁ = (5, 5, 1)` with start-order permutation `π = Equiv.swap 0 1`,
   `p(π 0) = 1 > 0 = p(π 1)`. -/
theorem zero_length_job_sharpness :
    (∃ (jobs : Fin 2 → Job ℕ ℕ) (π : Equiv.Perm (Fin 2)),
      (∀ i, (jobs i).startTime ≤ (jobs i).endTime) ∧
      IsEndOrdered jobs ∧
      IsStartOrderPerm jobs π ∧
      (computePredecessorsM jobs π).ret[0] = 1 ∧
      ¬ IsPredecessor jobs ⟨0, by omega⟩ (computePredecessorsM jobs π).ret[0]) ∧
    (∃ (jobs : Fin 2 → Job ℕ ℕ) (π : Equiv.Perm (Fin 2)),
      (∀ i, (jobs i).startTime ≤ (jobs i).endTime) ∧
      IsEndOrdered jobs ∧
      IsStartOrderPerm jobs π ∧
      findPredecessor jobs (π ⟨1, by omega⟩) < findPredecessor jobs (π ⟨0, by omega⟩)) := by
  constructor
  · let jobs : Fin 2 → Job ℕ ℕ
      | ⟨0, _⟩ => ⟨5, 5, 1⟩
      | ⟨1, _⟩ => ⟨6, 7, 1⟩
    have hord : IsEndOrdered jobs := by
      rw [isEndOrdered_iff]
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [jobs]
    have hstart : IsStartOrderPerm jobs (Equiv.refl (Fin 2)) := by
      rw [isStartOrderPerm_iff]
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [jobs]
    have hfp1 : findPredecessor jobs ⟨1, by omega⟩ = 1 := by
      symm
      apply (isPredecessor_iff_eq_findPredecessor hord ⟨1, by omega⟩ 1).mp
      rw [isPredecessor_iff_split hord]
      refine ⟨by decide, fun m hm ↦ ?_, fun m hkm hmi ↦ by dsimp at hmi; omega⟩
      fin_cases m <;> simp_all [jobs]
    have hcomp0 : (computePredecessorsM jobs (Equiv.refl (Fin 2))).ret[0] = 1 := by
      have hvec : (computePredecessorsM jobs (Equiv.refl (Fin 2))).ret =
          ((Vector.replicate 2 0).set 1 1).set 0 1 := by
        rw [computePredecessorsM_succ_ret]
        simp only [Equiv.refl_apply, hfp1]
        rw [computePredecessorsRangeM_succ]
        simp only [Equiv.refl_apply, scanBackM_succ, jobs]
        norm_num
        rw [computePredecessorsRangeM_succ]
        simp only [Equiv.refl_apply, scanBackM_succ]
        norm_num
      rw [hvec]
      decide
    refine ⟨jobs, Equiv.refl (Fin 2), ?_, hord, hstart, hcomp0, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro hpred
      have hle : (computePredecessorsM jobs (Equiv.refl (Fin 2))).ret[0] ≤ 0 := hpred.le_val
      omega
  · let jobs : Fin 2 → Job ℕ ℕ
      | ⟨0, _⟩ => ⟨5, 5, 1⟩
      | ⟨1, _⟩ => ⟨5, 5, 1⟩
    let π : Equiv.Perm (Fin 2) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hord : IsEndOrdered jobs := by
      rw [isEndOrdered_iff]
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [jobs]
    have hstart : IsStartOrderPerm jobs π := by
      rw [isStartOrderPerm_iff]
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [jobs, π]
    have hfp0 : findPredecessor jobs (π ⟨1, by omega⟩) = 0 := by
      have hπ1 : π ⟨1, by omega⟩ = ⟨0, by omega⟩ := by decide
      rw [hπ1]
      have hle : findPredecessor jobs ⟨0, by omega⟩ ≤ 0 := findPredecessor_le jobs ⟨0, by omega⟩
      omega
    have hfp1 : findPredecessor jobs (π ⟨0, by omega⟩) = 1 := by
      have hπ0 : π ⟨0, by omega⟩ = ⟨1, by omega⟩ := by decide
      rw [hπ0]
      symm
      apply (isPredecessor_iff_eq_findPredecessor hord ⟨1, by omega⟩ 1).mp
      rw [isPredecessor_iff_split hord]
      refine ⟨by decide, fun m hm ↦ ?_, fun m hkm hmi ↦ by dsimp at hmi; omega⟩
      fin_cases m <;> simp_all [jobs]
    refine ⟨jobs, π, ?_, hord, hstart, by omega⟩
    intro i; fin_cases i <;> decide

end SharpnessWitness

end Papers.arxiv_2506_22922
