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

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2506_22922.Defs
public import Papers.arxiv_2506_22922.Predecessors

import Mathlib.Data.Finset.Max

/-!
# Weighted Job Scheduling: Dynamic Programming, Backtracking, and Full GPI Pipeline

This module formalizes:
1. The weighted job scheduling DP recurrence `dp[0] = 0`, `dp[i] = max(dp[i - 1], w_i + dp[p[i]])`
   (`main.tex`, Sections 2.1 and 3.4), its strong-induction optimality proof, and its `O(n)`
   runtime in `TimeM ℕ`.
2. Optimal schedule recovery via backtracking (`main.tex`, Section 2.1 line 72, Section 3 line 115,
   Section 3.4 line 297) in `O(n)` time, returning a strictly sorted compatible schedule achieving
   `dp[n]`.
3. Acyclicity of the DP dependency DAG and predecessor tree (`main.tex`, Section 3.4,
   Parallelizability, line 304).
4. Classical DP (Algorithm 1, `main.tex`, lines 74–91) with `O(S(n) + n log n)` time and
   `≤ n * (Nat.log 2 n + 1)` binary-search queries.
5. The full Global Predecessor Indexing (GPI) pipeline (`main.tex`, Section 3):
   Phase 1 (end-time sort & state expansion) → Phase 2 (start-time sort) → Phase 3 (Algorithm 2
   predecessor indexing) → Phase 4 (DP & backtracking), running in `O(S(n) + n)` time (and
   `O(n)` whenever `S(n) = O(n)`).

## Main definitions

* `Papers.arxiv_2506_22922.dpTableM`: `O(n)` DP table builder in `TimeM ℕ`.
* `Papers.arxiv_2506_22922.backtrackM`: `O(n)` optimal schedule recovery in `TimeM ℕ`.
* `Papers.arxiv_2506_22922.dpDepEdge`, `predDepEdge`: dependency DAG relations for the DP table.
* `Papers.arxiv_2506_22922.TimedSorter`: abstract interface for a verified `TimeM ℕ` sorting
  algorithm returning a sorting permutation with worst-case time bound `S(n)` (instantiated in
  `LinearSort.lean` with Counting Sort, Radix Sort, and Comparison Merge Sort).
* `Papers.arxiv_2506_22922.classicalWJSM`: Algorithm 1 (Classical DP Weighted Job Scheduling).
* `Papers.arxiv_2506_22922.gpiWJSM`, `gpiWJSNoBSM`: full GPI pipeline with Algorithm 2 (1 binary
  search) and its `end_index = n` variant (0 binary searches).

## Main results

* `Papers.arxiv_2506_22922.dpTableM_isOptimalWeight`: `dp[n]` is the optimal schedule weight.
* `Papers.arxiv_2506_22922.backtrackM_spec`: backtracking produces a strictly sorted compatible
  schedule achieving `dp[n]` in `≤ n` steps.
* `Papers.arxiv_2506_22922.dpDepEdge_acyclic`: the DP dependency graph is acyclic.
* `Papers.arxiv_2506_22922.classicalWJSM_isOptimalWeight` and `classicalWJSM_time_le`:
  correctness and `O(S(n) + n log n)` runtime of Algorithm 1.
* `Papers.arxiv_2506_22922.gpiWJSM_spec`, `gpiWJSM_isOptimalWeight`,
  `gpiWJSM_eq_classicalWJSM`, `gpiWJSM_time_le`, and `gpiWJSM_time_linear_of_linear_sort`:
  end-to-end correctness and `O(S(n) + n)` (and `O(n)` with linear-time sorting) complexity of GPI.
-/

public section

namespace Papers.arxiv_2506_22922

open Cslib.Algorithms.Lean (TimeM)
open Cslib.Query (ProbeQuery)

universe u v

/-- Universe-polymorphic sequential composition for `TimeM ℕ` across distinct result universes. -/
private def tbind {α : Type u} {β : Type v} (m : TimeM ℕ α) (f : α → TimeM ℕ β) : TimeM ℕ β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

section DPTable

variable {τ : Type u} {W : Type v} {n : ℕ}

/-- Prefix optimality specification: `v` is the greatest weight among compatible schedules
using only the first `k` jobs (`j.val < k`) (`main.tex`, Section 2.1 line 68, Section 3.4
line 301). -/
def IsOptimalPrefixWeight [LE τ] [AddCommMonoid W] [LinearOrder W]
    (jobs : Fin n → Job τ W) (k : ℕ) (v : W) : Prop :=
  IsGreatest
    (scheduleWeight jobs '' {S : Finset (Fin n) | IsCompatibleSchedule jobs S ∧ ∀ j ∈ S, j.val < k})
    v

/-- Iterative DP table construction over the first `k` jobs (`main.tex`, Section 3.4):
`dp[0] = 0`, `dp[i + 1] = max(dp[i], w_i + dp[min(p[i], i)])`, charging 1 tick per job. -/
def dpTableAuxM [AddCommMonoid W] [LinearOrder W] (jobs : Fin n → Job τ W)
    (pred : Vector ℕ n) :
    (k : ℕ) → (k ≤ n) → Vector W (n + 1) → TimeM ℕ (Vector W (n + 1))
  | 0, _, dp => pure dp
  | k + 1, hk, dp => do
    let dp₁ ← dpTableAuxM jobs pred k (by omega) dp
    TimeM.tick 1
    let prev := dp₁[k]
    let pIdx := min pred[k] k
    let take := (jobs ⟨k, by omega⟩).weight + dp₁[pIdx]
    pure (dp₁.set (k + 1) (max prev take))

/-- Full DP table computation (`main.tex`, Section 3.4, lines 292–297) in `TimeM ℕ`, charging
1 tick for base-case initialization `dp[0] = 0` plus 1 tick per job `i = 0, ..., n - 1`. -/
def dpTableM [AddCommMonoid W] [LinearOrder W] (jobs : Fin n → Job τ W)
    (pred : Vector ℕ n) : TimeM ℕ (Vector W (n + 1)) := do
  TimeM.tick 1
  dpTableAuxM jobs pred n le_rfl (Vector.replicate (n + 1) 0)

/-- Exact time cost of `dpTableAuxM`: `k` ticks. -/
@[simp]
theorem dpTableAuxM_time [AddCommMonoid W] [LinearOrder W] (jobs : Fin n → Job τ W)
    (pred : Vector ℕ n) (k : ℕ) (hk : k ≤ n) (dp : Vector W (n + 1)) :
    (dpTableAuxM jobs pred k hk dp).time = k := by
  induction k with
  | zero => simp [dpTableAuxM]
  | succ k ih =>
    simp [dpTableAuxM, ih]

/-- Exact time cost of `dpTableM`: `n + 1` ticks (`O(n)` time, `main.tex`, line 297). -/
@[simp]
theorem dpTableM_time [AddCommMonoid W] [LinearOrder W] (jobs : Fin n → Job τ W)
    (pred : Vector ℕ n) :
    (dpTableM jobs pred).time = n + 1 := by
  simp [dpTableM]
  omega

/-- Entries at indices `≤ k` are preserved by subsequent DP steps `k ≤ m`. -/
private lemma dpTableAuxM_getElem_eq_of_le [AddCommMonoid W] [LinearOrder W]
    (jobs : Fin n → Job τ W) (pred : Vector ℕ n) (dp : Vector W (n + 1))
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) {j : ℕ} (hj : j ≤ k) :
    (dpTableAuxM jobs pred m hm dp).ret[j] =
      (dpTableAuxM jobs pred k (hkm.trans hm) dp).ret[j] := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · rw [dpTableAuxM]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hne : m + 1 ≠ j := by omega
      simp only [Vector.getElem_set, hne, ↓reduceIte]
      exact ih (by omega) (by omega)
    · rfl

/-- Base case `dp[0] = 0` (`main.tex`, Section 2.1 line 72, Section 3.4 line 297). -/
@[simp]
theorem dpTableM_zero [AddCommMonoid W] [LinearOrder W] (jobs : Fin n → Job τ W)
    (pred : Vector ℕ n) :
    (dpTableM jobs pred).ret[0] = 0 := by
  simp only [dpTableM, TimeM.ret_bind]
  rw [dpTableAuxM_getElem_eq_of_le jobs pred _ (Nat.zero_le n) le_rfl (le_refl 0)]
  simp [dpTableAuxM]

/-- DP recurrence identity (`main.tex`, Section 2.1 line 70 and Section 3.4 line 295):
for every `k < n` with `pred[k] ≤ k`,
`dp[k + 1] = max(dp[k], w_k + dp[pred[k]])`. -/
theorem dpTableM_succ [AddCommMonoid W] [LinearOrder W] (jobs : Fin n → Job τ W)
    (pred : Vector ℕ n) {k : ℕ} (hk : k < n) (hpred : pred[k] ≤ k) :
    (dpTableM jobs pred).ret[k + 1] =
      max (dpTableM jobs pred).ret[k]
        ((jobs ⟨k, hk⟩).weight + (dpTableM jobs pred).ret[pred[k]]) := by
  simp only [dpTableM, TimeM.ret_bind]
  set dp0 := Vector.replicate (n + 1) (0 : W)
  have h1 := dpTableAuxM_getElem_eq_of_le jobs pred dp0
    (show k + 1 ≤ n by omega) le_rfl (le_refl (k + 1))
  have h2 := dpTableAuxM_getElem_eq_of_le jobs pred dp0
    (show k ≤ n by omega) le_rfl (le_refl k)
  have h3 := dpTableAuxM_getElem_eq_of_le jobs pred dp0
    (show k ≤ n by omega) le_rfl hpred
  rw [h1, h2, h3, dpTableAuxM]
  simp only [TimeM.ret_bind, TimeM.ret_pure, Vector.getElem_set_self, Nat.min_eq_left hpred]

/-- Unconditional DP recurrence with `min pred[k] k`. -/
theorem dpTableM_succ_min [AddCommMonoid W] [LinearOrder W] (jobs : Fin n → Job τ W)
    (pred : Vector ℕ n) {k : ℕ} (hk : k < n) :
    (dpTableM jobs pred).ret[k + 1] =
      max (dpTableM jobs pred).ret[k]
        ((jobs ⟨k, hk⟩).weight + (dpTableM jobs pred).ret[min pred[k] k]) := by
  simp only [dpTableM, TimeM.ret_bind]
  set dp0 := Vector.replicate (n + 1) (0 : W)
  have h1 := dpTableAuxM_getElem_eq_of_le jobs pred dp0
    (show k + 1 ≤ n by omega) le_rfl (le_refl (k + 1))
  have h2 := dpTableAuxM_getElem_eq_of_le jobs pred dp0
    (show k ≤ n by omega) le_rfl (le_refl k)
  have h3 := dpTableAuxM_getElem_eq_of_le jobs pred dp0
    (show k ≤ n by omega) le_rfl (j := min pred[k] k) (Nat.min_le_right _ _)
  rw [h1, h2, h3, dpTableAuxM]
  simp only [TimeM.ret_bind, TimeM.ret_pure, Vector.getElem_set_self]

/-- The DP table values are monotone nondecreasing in `k ≤ n`. -/
theorem dpTableM_mono [AddCommMonoid W] [LinearOrder W] (jobs : Fin n → Job τ W)
    (pred : Vector ℕ n) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    (dpTableM jobs pred).ret[j] ≤ (dpTableM jobs pred).ret[k] := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · calc (dpTableM jobs pred).ret[j]
          ≤ (dpTableM jobs pred).ret[k] := ih (by omega) (by omega)
        _ ≤ (dpTableM jobs pred).ret[k + 1] := by
            rw [dpTableM_succ_min jobs pred (by omega)]
            exact le_max_left _ _
    · exact le_rfl

/-- **Correctness of Dynamic Programming by Strong Induction** (`main.tex`, Section 3.4,
Correctness, lines 299–302): for every `k ≤ n`, `dp[k]` is the greatest total weight of any
pairwise compatible subset of the first `k` jobs in `end_ordered`. Works for arbitrary weights
in any ordered commutative monoid (`ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℝ≥0`). -/
theorem dpTableM_isOptimalPrefixWeight [Preorder τ] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {jobs : Fin n → Job τ W} {pred : Vector ℕ n}
    (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hpred : ∀ i : Fin n, IsPredecessor jobs i pred[i.val]) :
    ∀ k : ℕ, (hk : k ≤ n) → IsOptimalPrefixWeight jobs k (dpTableM jobs pred).ret[k] := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      rw [dpTableM_zero]
      refine ⟨⟨∅, ⟨isCompatibleSchedule_empty jobs, fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩,
        scheduleWeight_empty jobs⟩, ?_⟩
      rintro w ⟨S, ⟨_, hS⟩, rfl⟩
      have hS0 : S = ∅ := by
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        have := hS j hj
        omega
      rw [hS0, scheduleWeight_empty]
    | succ m =>
      let idx : Fin n := ⟨m, by omega⟩
      have hp_spec : IsPredecessor jobs idx pred[m] := hpred idx
      have hp_le : pred[m] ≤ m := hp_spec.le_val
      have hrec : (dpTableM jobs pred).ret[m + 1] =
          max (dpTableM jobs pred).ret[m]
            ((jobs idx).weight + (dpTableM jobs pred).ret[pred[m]]) :=
        dpTableM_succ jobs pred (by omega) hp_le
      have ihm := ih m (Nat.lt_succ_self m) (by omega)
      have ihp := ih pred[m] (by omega) (by omega)
      rw [hrec]
      constructor
      · -- Achievability: either exclude `idx` (use `S₁`) or include `idx` (use `insert idx S₂`).
        rcases le_total (dpTableM jobs pred).ret[m]
            ((jobs idx).weight + (dpTableM jobs pred).ret[pred[m]]) with hle | hle
        · rw [max_eq_right hle]
          rcases ihp.1 with ⟨S₂, ⟨hS₂_compat, hS₂_lt⟩, hS₂_wt⟩
          have hidx_not_mem : idx ∉ S₂ := by
            intro hmem
            have := hS₂_lt idx hmem
            dsimp [idx] at this
            omega
          refine ⟨insert idx S₂, ⟨?_, ?_⟩, ?_⟩
          · refine hS₂_compat.insert fun j hj _ ↦ ?_
            have hjp : j.val < pred[m] := hS₂_lt j hj
            exact (Job.compatible_iff _ _).mpr (Or.inl (hp_spec.endTime_le_of_lt hord hjp))
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj₂
            · dsimp [idx]; omega
            · have := hS₂_lt j hj₂; omega
          · rw [scheduleWeight_insert jobs hidx_not_mem, hS₂_wt]
        · rw [max_eq_left hle]
          rcases ihm.1 with ⟨S₁, ⟨hS₁_compat, hS₁_lt⟩, hS₁_wt⟩
          exact ⟨S₁, ⟨hS₁_compat, fun j hj ↦ Nat.lt_succ_of_lt (hS₁_lt j hj)⟩, hS₁_wt⟩
      · -- Upper bound over all compatible schedules `S` in prefix `m + 1`.
        rintro w ⟨S, ⟨hS_compat, hS_lt⟩, rfl⟩
        by_cases hmem : idx ∈ S
        · -- Case 1: job `idx` is included in `S`.
          let S' := S.erase idx
          have hS'_compat : IsCompatibleSchedule jobs S' :=
            hS_compat.subset (Finset.erase_subset idx S)
          have hS'_lt : ∀ j ∈ S', j.val < pred[m] := by
            intro j hj
            have hj_ne : j ≠ idx := (Finset.mem_erase.mp hj).1
            have hj_mem : j ∈ S := (Finset.mem_erase.mp hj).2
            have hj_le : j ≤ idx := Fin.mk_le_mk.mpr (by
              have := hS_lt j hj_mem
              omega)
            have hend : (jobs j).endTime ≤ (jobs idx).endTime := hord.endTime_le hj_le
            have hcompat : (jobs j).Compatible (jobs idx) :=
              (isCompatibleSchedule_iff jobs S).mp hS_compat hj_mem hmem hj_ne
            have hle_start : (jobs j).endTime ≤ (jobs idx).startTime :=
              (Job.compatible_iff_end_le_start_of_end_le (hval j) hend).mp hcompat
            exact (hp_spec.endTime_le_startTime_iff hord hval j).mp hle_start
          have hS'_wt : scheduleWeight jobs S' ≤ (dpTableM jobs pred).ret[pred[m]] :=
            ihp.2 ⟨S', ⟨hS'_compat, hS'_lt⟩, rfl⟩
          have hsum : scheduleWeight jobs S = (jobs idx).weight + scheduleWeight jobs S' := by
            have h := scheduleWeight_insert jobs (S := S') (i := idx) (Finset.notMem_erase idx S)
            simpa only [S', Finset.insert_erase hmem] using h
          rw [hsum]
          exact (add_le_add_right hS'_wt (jobs idx).weight).trans (le_max_right _ _)
        · -- Case 2: job `idx` is excluded from `S`.
          have hS_lt_m : ∀ j ∈ S, j.val < m := by
            intro j hj
            have h1 := hS_lt j hj
            have hne : j.val ≠ m := fun heq ↦ hmem (by
              have : j = idx := Fin.ext heq
              rwa [← this])
            omega
          exact (ihm.2 ⟨S, ⟨hS_compat, hS_lt_m⟩, rfl⟩).trans (le_max_left _ _)

/-- **Global DP Optimality Theorem** (`main.tex`, Section 3.4, line 301):
`dp[n]` equals the maximum achievable total weight over all compatible subsets of `jobs`. -/
theorem dpTableM_isOptimalWeight [Preorder τ] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {jobs : Fin n → Job τ W} {pred : Vector ℕ n}
    (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hpred : ∀ i : Fin n, IsPredecessor jobs i pred[i.val]) :
    IsOptimalWeight jobs (dpTableM jobs pred).ret[n] := by
  have h := dpTableM_isOptimalPrefixWeight hord hval hpred n le_rfl
  rw [isOptimalWeight_iff]
  unfold IsOptimalPrefixWeight at h
  have hset : {S : Finset (Fin n) | IsCompatibleSchedule jobs S ∧ ∀ j ∈ S, j.val < n} =
      {S : Finset (Fin n) | IsCompatibleSchedule jobs S} := by
    ext S
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ j _
    exact j.isLt
  rwa [hset] at h

end DPTable

section Backtracking

variable {τ : Type u} {W : Type v} {n : ℕ}

/-- Backtracking helper (`main.tex`, Section 2.1, line 72): starting from `k` down to `0`,
if `dp[k] = dp[k - 1]` exclude job `k - 1` and continue from `k - 1`; otherwise include job
`k - 1` and continue from `pred[k - 1]`. Prepending selected indices onto `acc` produces the
schedule directly in increasing end-order. Charges 1 tick per backtracking step. -/
def backtrackAuxM [DecidableEq W] (pred : Vector ℕ n) (dp : Vector W (n + 1)) :
    (k : ℕ) → (k ≤ n) → List (Fin n) → TimeM ℕ (List (Fin n))
  | 0, _, acc => pure acc
  | k + 1, hk, acc => do
    TimeM.tick 1
    if dp[k + 1] = dp[k] then
      backtrackAuxM pred dp k (by omega) acc
    else
      backtrackAuxM pred dp (min pred[k] k) (by omega) (⟨k, by omega⟩ :: acc)
termination_by k => k
decreasing_by all_goals omega

/-- Full optimal-schedule backtracking pass (`main.tex`, Section 2.1 line 72, Section 3
line 115, Section 3.4 line 297). -/
def backtrackM [DecidableEq W] (pred : Vector ℕ n) (dp : Vector W (n + 1)) :
    TimeM ℕ (List (Fin n)) :=
  backtrackAuxM pred dp n le_rfl []

/-- Backtracking time bound: at most `k` ticks starting from index `k`. -/
theorem backtrackAuxM_time_le [DecidableEq W] (pred : Vector ℕ n) (dp : Vector W (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : List (Fin n)),
      (backtrackAuxM pred dp k hk acc).time ≤ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk acc
    cases k with
    | zero => simp [backtrackAuxM]
    | succ m =>
      rw [backtrackAuxM]
      simp only [TimeM.time_bind, TimeM.time_tick]
      split_ifs
      · have h := ih m (Nat.lt_succ_self m) (by omega) acc
        omega
      · have h := ih (min pred[m] m) (by omega) (by omega) (⟨m, by omega⟩ :: acc)
        omega

/-- Full backtracking runs in at most `n` steps (`O(n)` time, `main.tex`, lines 72 and 297). -/
theorem backtrackM_time_le [DecidableEq W] (pred : Vector ℕ n) (dp : Vector W (n + 1)) :
    (backtrackM pred dp).time ≤ n :=
  backtrackAuxM_time_le pred dp n le_rfl []

/-- Accumulator append property: `backtrackAuxM pred dp k hk acc` returns `prefix ++ acc`. -/
private lemma backtrackAuxM_ret_append [DecidableEq W] (pred : Vector ℕ n) (dp : Vector W (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : List (Fin n)),
      (backtrackAuxM pred dp k hk acc).ret = (backtrackAuxM pred dp k hk []).ret ++ acc := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk acc
    cases k with
    | zero => simp [backtrackAuxM]
    | succ m =>
      rw [backtrackAuxM, backtrackAuxM]
      simp only [TimeM.ret_bind]
      split_ifs
      · exact ih m (Nat.lt_succ_self m) (by omega) acc
      · rw [ih (min pred[m] m) (by omega) (by omega) (⟨m, by omega⟩ :: acc),
          ih (min pred[m] m) (by omega) (by omega) [⟨m, by omega⟩]]
        simp

/-- Proof-irrelevance congruence for `backtrackAuxM` when the index `k` is rewritten. -/
private lemma backtrackAuxM_congr [DecidableEq W] (pred : Vector ℕ n) (dp : Vector W (n + 1))
    {k₁ k₂ : ℕ} (heq : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) (acc : List (Fin n)) :
    backtrackAuxM pred dp k₁ h₁ acc = backtrackAuxM pred dp k₂ h₂ acc := by
  subst heq
  rfl

/-- Prefix specification of backtracking: starting from `k ≤ n`, `backtrackAuxM` returns a list
of job indices `< k` in strictly increasing end-order whose `Finset` is a compatible schedule
achieving weight `dp[k]`. -/
theorem backtrackAuxM_spec [Preorder τ] [AddCommMonoid W] [LinearOrder W]
    {jobs : Fin n → Job τ W} {pred : Vector ℕ n}
    (hord : IsEndOrdered jobs) (hpred : ∀ i : Fin n, IsPredecessor jobs i pred[i.val]) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let L := (backtrackAuxM pred (dpTableM jobs pred).ret k hk []).ret
      L.Pairwise (· < ·) ∧
      (∀ j ∈ L, j.val < k) ∧
      IsCompatibleSchedule jobs L.toFinset ∧
      scheduleWeight jobs L.toFinset = (dpTableM jobs pred).ret[k] := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      simp [backtrackAuxM]
    | succ m =>
      set dp := (dpTableM jobs pred).ret
      let idx : Fin n := ⟨m, by omega⟩
      have hp_spec : IsPredecessor jobs idx pred[m] := hpred idx
      have hp_le : pred[m] ≤ m := hp_spec.le_val
      have hrec : dp[m + 1] = max dp[m] ((jobs idx).weight + dp[pred[m]]) :=
        dpTableM_succ jobs pred (by omega) hp_le
      dsimp only
      rw [backtrackAuxM]
      simp only [TimeM.ret_bind]
      by_cases heq : dp[m + 1] = dp[m]
      · simp only [heq, ↓reduceIte]
        obtain ⟨hpair, hlt, hcompat, hwt⟩ := ih m (Nat.lt_succ_self m) (by omega)
        exact ⟨hpair, fun j hj ↦ Nat.lt_succ_of_lt (hlt j hj), hcompat, hwt⟩
      · simp only [heq, ↓reduceIte]
        have hmin : min pred[m] m = pred[m] := Nat.min_eq_left hp_le
        have htake : dp[m + 1] = (jobs idx).weight + dp[pred[m]] := by
          rcases max_choice dp[m] ((jobs idx).weight + dp[pred[m]]) with h | h
          · exact absurd (hrec.trans h) heq
          · exact hrec.trans h
        rw [backtrackAuxM_ret_append]
        have hrec_eq :
            (backtrackAuxM pred dp (min pred[m] m) (by omega) []).ret =
            (backtrackAuxM pred dp pred[m] (by omega) []).ret :=
          congrArg TimeM.ret (backtrackAuxM_congr pred dp hmin (by omega) (by omega) [])
        rw [hrec_eq]
        obtain ⟨hpair, hlt, hcompat, hwt⟩ := ih pred[m] (by omega) (by omega)
        set L₀ := (backtrackAuxM pred dp pred[m] (by omega) []).ret
        have hidx_not_mem : idx ∉ L₀.toFinset := by
          intro hmem
          have := hlt idx (List.mem_toFinset.mp hmem)
          dsimp [idx] at this
          omega
        have htoFin : (L₀ ++ [idx]).toFinset = insert idx L₀.toFinset := by
          ext x
          simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hpair, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
          have hb_eq : b = idx := List.mem_singleton.mp hb
          rw [hb_eq]
          have := hlt a ha
          exact Fin.mk_lt_mk.mpr (by omega)
        · intro j hj
          rcases List.mem_append.mp hj with hj₀ | hj₁
          · have := hlt j hj₀; omega
          · have := List.mem_singleton.mp hj₁
            rw [this]; dsimp [idx]; omega
        · rw [htoFin]
          refine hcompat.insert fun j hj _ ↦ ?_
          have hjp : j.val < pred[m] := hlt j (List.mem_toFinset.mp hj)
          exact (Job.compatible_iff _ _).mpr (Or.inl (hp_spec.endTime_le_of_lt hord hjp))
        · rw [htoFin, scheduleWeight_insert jobs hidx_not_mem, hwt, htake]

/-- **Correctness of Optimal Schedule Backtracking** (`main.tex`, Section 2.1 line 72,
Section 3 line 115, Section 3.4 line 297): `backtrackM` returns a strictly end-ordered
compatible schedule whose weight equals `dp[n]` (hence is globally optimal). -/
theorem backtrackM_spec [Preorder τ] [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {jobs : Fin n → Job τ W} {pred : Vector ℕ n}
    (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hpred : ∀ i : Fin n, IsPredecessor jobs i pred[i.val]) :
    let L := (backtrackM pred (dpTableM jobs pred).ret).ret
    L.Pairwise (· < ·) ∧
    L.Nodup ∧
    IsCompatibleSchedule jobs L.toFinset ∧
    scheduleWeight jobs L.toFinset = (dpTableM jobs pred).ret[n] ∧
    IsOptimalWeight jobs (scheduleWeight jobs L.toFinset) := by
  obtain ⟨hpair, _, hcompat, hwt⟩ := backtrackAuxM_spec hord hpred n le_rfl
  have hnodup : (backtrackM pred (dpTableM jobs pred).ret).ret.Nodup :=
    hpair.imp fun h ↦ ne_of_lt h
  have hopt := dpTableM_isOptimalWeight hord hval hpred
  refine ⟨hpair, hnodup, hcompat, hwt, ?_⟩
  change IsOptimalWeight jobs
    (scheduleWeight jobs (backtrackAuxM pred (dpTableM jobs pred).ret n le_rfl []).ret.toFinset)
  rwa [hwt]

end Backtracking

section DependencyDAG

variable {n : ℕ}

/-- Predecessor-only dependency edge `p(v) → v` on DP states `Fin (n + 1)`
(`main.tex`, Section 3.4, Parallelizability, line 304). -/
def predDepEdge (pred : Vector ℕ n) (u v : Fin (n + 1)) : Prop :=
  ∃ (hv : 1 ≤ v.val), pred[v.val - 1]'(by omega) = u.val

/-- Full DP recurrence dependency edge on `Fin (n + 1)`: state `v` depends on both `v - 1`
and `p(v)` (`dp[v] = max(dp[v - 1], w_v + dp[p[v]])`). -/
def dpDepEdge (pred : Vector ℕ n) (u v : Fin (n + 1)) : Prop :=
  u.val + 1 = v.val ∨ predDepEdge pred u v

/-- Whenever `pred[i] ≤ i` for all `i`, every DP dependency edge strictly increases index:
`u < v`. Hence `0, 1, ..., n` is a valid topological ordering. -/
theorem dpDepEdge_lt {pred : Vector ℕ n} (hbound : ∀ i : Fin n, pred[i.val] ≤ i.val)
    {u v : Fin (n + 1)} (h : dpDepEdge pred u v) : u < v := by
  rcases h with hstep | ⟨hv, hp⟩
  · exact Fin.mk_lt_mk.mpr (by omega)
  · have hle := hbound ⟨v.val - 1, by omega⟩
    exact Fin.mk_lt_mk.mpr (by dsimp at hle; omega)

/-- The DP dependency graph is acyclic: its transitive closure is irreflexive. -/
theorem dpDepEdge_acyclic {pred : Vector ℕ n} (hbound : ∀ i : Fin n, pred[i.val] ≤ i.val) :
    ∀ u : Fin (n + 1), ¬ Relation.TransGen (dpDepEdge pred) u u := by
  have htrans : ∀ {u v : Fin (n + 1)}, Relation.TransGen (dpDepEdge pred) u v → u < v := by
    intro u v h
    induction h with
    | single huv => exact dpDepEdge_lt hbound huv
    | tail _ hvw ih => exact ih.trans (dpDepEdge_lt hbound hvw)
  intro u hu
  exact lt_irrefl u (htrans hu)

/-- Every positive DP state `v ≥ 1` has a unique predecessor parent in `predDepEdge`
(forming a rooted tree on `Fin (n + 1)` with root `0`). -/
theorem predDepEdge_unique_parent {pred : Vector ℕ n} (hbound : ∀ i : Fin n, pred[i.val] ≤ i.val)
    {v : Fin (n + 1)} (hv : 1 ≤ v.val) :
    ∃! u : Fin (n + 1), predDepEdge pred u v := by
  have hle := hbound ⟨v.val - 1, by omega⟩
  refine ⟨⟨pred[v.val - 1]'(by omega), by dsimp at hle; omega⟩, ⟨hv, rfl⟩, ?_⟩
  rintro u ⟨_, hu⟩
  exact Fin.ext hu.symm

end DependencyDAG

section Pipelines

variable {τ : Type u} {W : Type v}

/-- Verified `TimeM ℕ` sorting algorithm over key type `τ` with worst-case runtime bound `bound n`
(`S(n)` in `main.tex`, Abstract, Sections 1, 3, and 5).
Instantiated in `LinearSort.lean` for Counting Sort (`O(n + K)`), LSD Radix Sort (`O(d(n + b))`),
and Comparison Merge Sort (`O(n log n)`). -/
structure TimedSorter (τ : Type u) [Preorder τ] where
  /-- Sorting procedure returning a permutation `σ` sorting `key ∘ σ` in nondecreasing order. -/
  sortM : {n : ℕ} → (Fin n → τ) → TimeM ℕ (Equiv.Perm (Fin n))
  /-- Worst-case time bound `S(n)`. -/
  bound : ℕ → ℕ
  /-- Correctness: the returned permutation sorts `key` in nondecreasing order. -/
  monotone_sort : ∀ {n : ℕ} (key : Fin n → τ), Monotone (key ∘ (sortM key).ret)
  /-- Complexity: runtime on any `n`-element input is at most `bound n`. -/
  time_le : ∀ {n : ℕ} (key : Fin n → τ), (sortM key).time ≤ bound n

/-- Helper for Algorithm 1 (`main.tex`, lines 84–87): computes the DP table using per-job
binary search `findPredecessorM` inside the DP loop. -/
def classicalDPLoopM [LE τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W] {n : ℕ}
    (jobs : Fin n → Job τ W) :
    (k : ℕ) → (k ≤ n) → Vector W (n + 1) → TimeM ℕ (Vector W (n + 1))
  | 0, _, dp => pure dp
  | k + 1, hk, dp =>
    tbind (classicalDPLoopM jobs k (by omega) dp) fun dp₁ ↦
    tbind (findPredecessorM jobs ⟨k, by omega⟩) fun pIdx ↦
    let prev := dp₁[k]
    let take := (jobs ⟨k, by omega⟩).weight + dp₁[min pIdx k]
    ⟨dp₁.set (k + 1) (max prev take), 1⟩

/-- Exact equivalence between Algorithm 1's inline binary-search DP loop and `dpTableAuxM`
evaluated on the precomputed predecessor vector `Vector.ofFn (findPredecessor jobs)`. -/
private lemma classicalDPLoopM_ret_eq [LE τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W]
    {n : ℕ} (jobs : Fin n → Job τ W) (k : ℕ) (hk : k ≤ n) (dp : Vector W (n + 1)) :
    (classicalDPLoopM jobs k hk dp).ret =
      (dpTableAuxM jobs (Vector.ofFn (findPredecessor jobs)) k hk dp).ret := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [classicalDPLoopM, dpTableAuxM]
    simp only [tbind, TimeM.ret_bind, TimeM.ret_pure, ret_findPredecessorM, ih, Vector.getElem_ofFn]

/-- Time bound for `classicalDPLoopM`: at most `k * (Nat.log 2 n + 2)` ticks. -/
private lemma classicalDPLoopM_time_le [LE τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W]
    {n : ℕ} (jobs : Fin n → Job τ W) (k : ℕ) (hk : k ≤ n) (dp : Vector W (n + 1)) :
    (classicalDPLoopM jobs k hk dp).time ≤ k * (Nat.log 2 n + 2) := by
  induction k with
  | zero => simp [classicalDPLoopM]
  | succ k ih =>
    rw [classicalDPLoopM]
    simp only [tbind]
    have hbs := time_findPredecessorM_le jobs ⟨k, by omega⟩
    have hrec := ih (by omega)
    rw [Nat.succ_mul]
    omega

/-- **Algorithm 1: Classical DP Weighted Job Scheduling** (`main.tex`, lines 74–91):
sorts jobs by increasing end time, then runs the DP loop with per-job binary search
`FindPredecessorBinarySearch(i)` and returns `dp[n]`. -/
def classicalWJSM [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W] {n : ℕ}
    (sorter : TimedSorter τ) (jobs : Fin n → Job τ W) : TimeM ℕ W :=
  tbind (sorter.sortM fun i ↦ (jobs i).endTime) fun σ ↦
  let endOrdered : Fin n → Job τ W := jobs ∘ σ
  let dpM := classicalDPLoopM endOrdered n le_rfl (Vector.replicate (n + 1) 0)
  ⟨dpM.ret[n], n + 1 + dpM.time⟩

/-- Correctness of Algorithm 1 (Classical DP): returns the optimal schedule weight for any
unsorted valid job instance. -/
theorem classicalWJSM_isOptimalWeight [Preorder τ] [DecidableLE τ] [AddCommMonoid W]
    [LinearOrder W] [IsOrderedAddMonoid W] {n : ℕ} (sorter : TimedSorter τ)
    {jobs : Fin n → Job τ W} (hval : ∀ j, (jobs j).Valid) :
    IsOptimalWeight jobs (classicalWJSM sorter jobs).ret := by
  simp only [classicalWJSM, tbind]
  set σ := (sorter.sortM fun i ↦ (jobs i).endTime).ret
  have hord : IsEndOrdered (jobs ∘ σ) :=
    (isEndOrdered_iff (jobs ∘ σ)).mpr (sorter.monotone_sort fun i ↦ (jobs i).endTime)
  have hval' : ∀ j, ((jobs ∘ σ) j).Valid := fun j ↦ hval (σ j)
  have hret := classicalDPLoopM_ret_eq (jobs ∘ σ) n le_rfl (Vector.replicate (n + 1) 0)
  rw [hret]
  have hpred : ∀ i : Fin n,
      IsPredecessor (jobs ∘ σ) i (Vector.ofFn (findPredecessor (jobs ∘ σ)))[i.val] := by
    intro i
    rw [Vector.getElem_ofFn]
    exact isPredecessor_findPredecessor hord i
  have hopt := dpTableM_isOptimalWeight hord hval' hpred
  exact (isOptimalWeight_comp_equiv jobs σ _).mp hopt

/-- Runtime bound of Algorithm 1 (Classical DP): `S(n) + n * (Nat.log 2 n + 1) + 2 * n + 1`
(`O(S(n) + n log n)` time, `main.tex`, Section 2.1). -/
theorem classicalWJSM_time_le [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W]
    {n : ℕ} (sorter : TimedSorter τ) (jobs : Fin n → Job τ W) :
    (classicalWJSM sorter jobs).time ≤ sorter.bound n + n * (Nat.log 2 n + 1) + 2 * n + 1 := by
  simp only [classicalWJSM, tbind]
  have hs := sorter.time_le (fun i ↦ (jobs i).endTime)
  have hdp := classicalDPLoopM_time_le (jobs ∘ (sorter.sortM fun i ↦ (jobs i).endTime).ret)
    n le_rfl (Vector.replicate (n + 1) 0)
  have hmul : n * (Nat.log 2 n + 2) = n * (Nat.log 2 n + 1) + n := by
    rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

/-- Query-monad model of Classical DP's `n` binary searches: runs `findPredecessorQ i` for
every `i ∈ {0, ..., n - 1}`. -/
def classicalAllPredecessorsQ : (n : ℕ) → (k : ℕ) → (k ≤ n) → Cslib.FreeM ProbeQuery (List ℕ)
  | _, 0, _ => pure []
  | n, k + 1, hk => do
    let rest ← classicalAllPredecessorsQ n k (by omega)
    let p ← findPredecessorQ (⟨k, by omega⟩ : Fin n)
    pure (rest ++ [p])

/-- Classical DP makes at most `n * (Nat.log 2 n + 1)` binary-search queries in total
(compared with at most `Nat.log 2 n + 1` for GPI Algorithm 2, or `0` for the `end_index = n`
variant). -/
theorem countQueries_classicalAllPredecessorsQ_le (oracle : {ι : Type} → ProbeQuery ι → ι)
    (n k : ℕ) (hk : k ≤ n) :
    (classicalAllPredecessorsQ n k hk).countQueries oracle ≤ k * (Nat.log 2 n + 1) := by
  induction k with
  | zero => simp [classicalAllPredecessorsQ]
  | succ k ih =>
    rw [classicalAllPredecessorsQ]
    simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, add_zero]
    have h1 := ih (by omega)
    have h2 := countQueries_findPredecessorQ_le oracle (⟨k, by omega⟩ : Fin n)
    rw [Nat.succ_mul]
    omega

/-- **Full Global Predecessor Indexing (GPI) Pipeline** (`main.tex`, Section 3):
- Phase 1 (§3.1): sort jobs by end time (`sorter.sortM`) and expand each job with its end-order.
- Phase 2 (§3.2): sort expanded jobs by start time (`sorter.sortM`), obtaining `π`.
- Phase 3 (§3.3): precompute all predecessor indices via Algorithm 2 (`computePredecessorsM`).
- Phase 4 (§3.4): run `dpTableM` and `backtrackM`, mapping the optimal schedule back to the
  original unsorted job indices.
Returns `(optimalWeight, optimalSchedule)`. -/
def gpiWJSM [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W] {n : ℕ}
    (sorter : TimedSorter τ) (jobs : Fin n → Job τ W) : TimeM ℕ (W × List (Fin n)) :=
  -- Phase 1: sort by end time and expand with end-order (`main.tex`, Section 3.1).
  tbind (sorter.sortM fun i ↦ (jobs i).endTime) fun σ ↦
  let endOrdered : Fin n → Job τ W := jobs ∘ σ
  let expanded : Fin n → ExpandedJob τ W n := expandWithEndOrder endOrdered
  -- Phase 2: sort expanded jobs by start time (`main.tex`, Section 3.2).
  tbind (sorter.sortM fun i ↦ (expanded i).job.startTime) fun π ↦
  -- Phase 3: precompute all predecessor indices in `O(n)` (`main.tex`, Section 3.3, Algorithm 2).
  tbind (computePredecessorsM endOrdered π) fun pred ↦
  -- Phase 4: DP and backtracking in `O(n)` (`main.tex`, Section 3.4).
  tbind (dpTableM endOrdered pred) fun dp ↦
  tbind (backtrackM pred dp) fun selEnd ↦
  ⟨(dp[n], selEnd.map σ), 2 * n⟩

/-- **Full GPI Pipeline with zero binary searches** (`main.tex`, Section 3.3 line 203):
identical to `gpiWJSM`, using `computePredecessorsNoBSM` (`end_index = n`) in Phase 3. -/
def gpiWJSNoBSM [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W] {n : ℕ}
    (sorter : TimedSorter τ) (jobs : Fin n → Job τ W) : TimeM ℕ (W × List (Fin n)) :=
  tbind (sorter.sortM fun i ↦ (jobs i).endTime) fun σ ↦
  let endOrdered : Fin n → Job τ W := jobs ∘ σ
  let expanded : Fin n → ExpandedJob τ W n := expandWithEndOrder endOrdered
  tbind (sorter.sortM fun i ↦ (expanded i).job.startTime) fun π ↦
  tbind (computePredecessorsNoBSM endOrdered π) fun pred ↦
  tbind (dpTableM endOrdered pred) fun dp ↦
  tbind (backtrackM pred dp) fun selEnd ↦
  ⟨(dp[n], selEnd.map σ), 2 * n⟩

/-- Shared correctness proof for the Phase 4 (DP + backtracking + un-permutation) suffix of GPI. -/
private lemma gpi_phase4_spec [Preorder τ] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {n : ℕ} {jobs : Fin n → Job τ W} {σ : Equiv.Perm (Fin n)}
    (hord : IsEndOrdered (jobs ∘ σ)) (hval : ∀ j, (jobs j).Valid)
    {pred : Vector ℕ n} (hpred : ∀ i : Fin n, IsPredecessor (jobs ∘ σ) i pred[i.val]) :
    let dp := (dpTableM (jobs ∘ σ) pred).ret
    let sel := (backtrackM pred dp).ret.map σ
    IsOptimalWeight jobs dp[n] ∧
    sel.Nodup ∧
    IsCompatibleSchedule jobs sel.toFinset ∧
    scheduleWeight jobs sel.toFinset = dp[n] := by
  have hval' : ∀ j, ((jobs ∘ σ) j).Valid := fun j ↦ hval (σ j)
  have hopt_ord : IsOptimalWeight (jobs ∘ σ) (dpTableM (jobs ∘ σ) pred).ret[n] :=
    dpTableM_isOptimalWeight hord hval' hpred
  obtain ⟨_, hnodup_end, hcompat_end, hwt_end, _⟩ := backtrackM_spec hord hval' hpred
  set L := (backtrackM pred (dpTableM (jobs ∘ σ) pred).ret).ret
  have hfin_eq : (L.map σ).toFinset = L.toFinset.map σ.toEmbedding := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨(isOptimalWeight_comp_equiv jobs σ _).mp hopt_ord,
    hnodup_end.map σ.injective, ?_, ?_⟩
  · rw [hfin_eq]
    exact (isCompatibleSchedule_comp_equiv jobs σ L.toFinset).mp hcompat_end
  · rw [hfin_eq, ← scheduleWeight_comp_equiv jobs σ L.toFinset, hwt_end]

/-- **Main Correctness Theorem for GPI (`gpiWJSM`)** (`main.tex`, Abstract, Sections 1, 3, 5):
for any unsorted valid job instance `jobs`, `gpiWJSM` returns the optimal schedule weight and a
duplicate-free pairwise compatible schedule attaining that optimal weight. -/
theorem gpiWJSM_spec [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {n : ℕ} (sorter : TimedSorter τ)
    {jobs : Fin n → Job τ W} (hval : ∀ j, (jobs j).Valid) :
    let res := (gpiWJSM sorter jobs).ret
    IsOptimalWeight jobs res.1 ∧
    res.2.Nodup ∧
    IsCompatibleSchedule jobs res.2.toFinset ∧
    scheduleWeight jobs res.2.toFinset = res.1 := by
  simp only [gpiWJSM, tbind]
  set σ := (sorter.sortM fun i ↦ (jobs i).endTime).ret
  set endOrdered := jobs ∘ σ
  set π := (sorter.sortM fun i ↦ (expandWithEndOrder endOrdered i).job.startTime).ret
  have hord : IsEndOrdered endOrdered :=
    (isEndOrdered_iff endOrdered).mpr (sorter.monotone_sort fun i ↦ (jobs i).endTime)
  have hval' : ∀ j, (endOrdered j).Valid := fun j ↦ hval (σ j)
  have hstart : IsStartOrderPerm endOrdered π := by
    rw [isStartOrderPerm_iff]
    intro i j hij
    have h1 : (expandWithEndOrder endOrdered (π i)).job.startTime ≤
        (expandWithEndOrder endOrdered (π j)).job.startTime :=
      sorter.monotone_sort (fun k ↦ (expandWithEndOrder endOrdered k).job.startTime) hij
    rwa [expandWithEndOrder_job, expandWithEndOrder_job] at h1
  have hpred : ∀ i : Fin n,
      IsPredecessor endOrdered i (computePredecessorsM endOrdered π).ret[i.val] :=
    fun i ↦ isPredecessor_computePredecessorsM hord hval' hstart i
  exact gpi_phase4_spec hord hval hpred

/-- Optimality of the numeric answer returned by `gpiWJSM`. -/
theorem gpiWJSM_isOptimalWeight [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {n : ℕ} (sorter : TimedSorter τ)
    {jobs : Fin n → Job τ W} (hval : ∀ j, (jobs j).Valid) :
    IsOptimalWeight jobs (gpiWJSM sorter jobs).ret.1 :=
  (gpiWJSM_spec sorter hval).1

/-- GPI and Classical DP (Algorithm 1) compute the exact same optimal schedule weight on every
valid instance. -/
theorem gpiWJSM_eq_classicalWJSM [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {n : ℕ} (sorter : TimedSorter τ)
    {jobs : Fin n → Job τ W} (hval : ∀ j, (jobs j).Valid) :
    (gpiWJSM sorter jobs).ret.1 = (classicalWJSM sorter jobs).ret :=
  ((isOptimalWeight_iff jobs _).mp (gpiWJSM_isOptimalWeight sorter hval)).unique
    ((isOptimalWeight_iff jobs _).mp (classicalWJSM_isOptimalWeight sorter hval))

/-- **Main Time Complexity Theorem for GPI (`O(S(n) + n)`)** (`main.tex`, Abstract, Sections 1,
3, and 5): with any sorting algorithm of worst-case runtime `S(n)`, the full GPI pipeline
(including both sorts, predecessor indexing, DP table, and optimal schedule backtracking) runs
in at most `2 * S(n) + 9 * n + 2` ticks. -/
theorem gpiWJSM_time_le [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W] {n : ℕ}
    (sorter : TimedSorter τ) (jobs : Fin n → Job τ W) :
    (gpiWJSM sorter jobs).time ≤ 2 * sorter.bound n + 9 * n + 2 := by
  simp only [gpiWJSM, tbind]
  set σ := (sorter.sortM fun i ↦ (jobs i).endTime).ret
  set endOrdered := jobs ∘ σ
  set π := (sorter.sortM fun i ↦ (expandWithEndOrder endOrdered i).job.startTime).ret
  have hs1 := sorter.time_le (fun i ↦ (jobs i).endTime)
  have hs2 := sorter.time_le (fun i ↦ (expandWithEndOrder endOrdered i).job.startTime)
  have hp := computePredecessorsM_time_le endOrdered π
  have hdp := dpTableM_time endOrdered (computePredecessorsM endOrdered π).ret
  have hbt := backtrackM_time_le (computePredecessorsM endOrdered π).ret
    (dpTableM endOrdered (computePredecessorsM endOrdered π).ret).ret
  omega

/-- **Main Linear-Time Corollary (`O(n)`)** (`main.tex`, Abstract, Sections 1, 3, and 5):
whenever the sorting algorithm runs in linear time `S(n) ≤ C * n + D`, the complete GPI pipeline
solves Weighted Job Scheduling in linear time `(2 * C + 9) * n + (2 * D + 2)`. -/
theorem gpiWJSM_time_linear_of_linear_sort [Preorder τ] [DecidableLE τ] [AddCommMonoid W]
    [LinearOrder W] {n C D : ℕ} (sorter : TimedSorter τ)
    (hlin : sorter.bound n ≤ C * n + D) (jobs : Fin n → Job τ W) :
    (gpiWJSM sorter jobs).time ≤ (2 * C + 9) * n + (2 * D + 2) := by
  have h := gpiWJSM_time_le sorter jobs
  have hmul : (2 * C + 9) * n = 2 * (C * n) + 9 * n := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- **Correctness of the zero-binary-search GPI pipeline (`gpiWJSNoBSM`)** (`main.tex`,
Section 3.3, line 203). -/
theorem gpiWJSNoBSM_spec [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {n : ℕ} (sorter : TimedSorter τ)
    {jobs : Fin n → Job τ W} (hval : ∀ j, (jobs j).Valid) :
    let res := (gpiWJSNoBSM sorter jobs).ret
    IsOptimalWeight jobs res.1 ∧
    res.2.Nodup ∧
    IsCompatibleSchedule jobs res.2.toFinset ∧
    scheduleWeight jobs res.2.toFinset = res.1 := by
  simp only [gpiWJSNoBSM, tbind]
  set σ := (sorter.sortM fun i ↦ (jobs i).endTime).ret
  set endOrdered := jobs ∘ σ
  set π := (sorter.sortM fun i ↦ (expandWithEndOrder endOrdered i).job.startTime).ret
  have hord : IsEndOrdered endOrdered :=
    (isEndOrdered_iff endOrdered).mpr (sorter.monotone_sort fun i ↦ (jobs i).endTime)
  have hval' : ∀ j, (endOrdered j).Valid := fun j ↦ hval (σ j)
  have hstart : IsStartOrderPerm endOrdered π := by
    rw [isStartOrderPerm_iff]
    intro i j hij
    have h1 : (expandWithEndOrder endOrdered (π i)).job.startTime ≤
        (expandWithEndOrder endOrdered (π j)).job.startTime :=
      sorter.monotone_sort (fun k ↦ (expandWithEndOrder endOrdered k).job.startTime) hij
    rwa [expandWithEndOrder_job, expandWithEndOrder_job] at h1
  have hpred : ∀ i : Fin n,
      IsPredecessor endOrdered i (computePredecessorsNoBSM endOrdered π).ret[i.val] := by
    intro i
    rw [computePredecessorsNoBSM_correct hord hval' hstart i]
    exact isPredecessor_findPredecessor hord i
  exact gpi_phase4_spec hord hval hpred

/-- **Time Complexity of `gpiWJSNoBSM`**: `≤ 2 * S(n) + 8 * n + 1` ticks with **zero**
binary searches. -/
theorem gpiWJSNoBSM_time_le [Preorder τ] [DecidableLE τ] [AddCommMonoid W] [LinearOrder W] {n : ℕ}
    (sorter : TimedSorter τ) (jobs : Fin n → Job τ W) :
    (gpiWJSNoBSM sorter jobs).time ≤ 2 * sorter.bound n + 8 * n + 1 := by
  simp only [gpiWJSNoBSM, tbind]
  set σ := (sorter.sortM fun i ↦ (jobs i).endTime).ret
  set endOrdered := jobs ∘ σ
  set π := (sorter.sortM fun i ↦ (expandWithEndOrder endOrdered i).job.startTime).ret
  have hs1 := sorter.time_le (fun i ↦ (jobs i).endTime)
  have hs2 := sorter.time_le (fun i ↦ (expandWithEndOrder endOrdered i).job.startTime)
  have hp := computePredecessorsNoBSM_time_le endOrdered π
  have hdp := dpTableM_time endOrdered (computePredecessorsNoBSM endOrdered π).ret
  have hbt := backtrackM_time_le (computePredecessorsNoBSM endOrdered π).ret
    (dpTableM endOrdered (computePredecessorsNoBSM endOrdered π).ret).ret
  omega

end Pipelines

end Papers.arxiv_2506_22922
