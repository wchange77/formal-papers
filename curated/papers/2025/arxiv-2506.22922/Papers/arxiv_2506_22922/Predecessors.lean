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
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2506_22922.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Global Predecessor Indexing (GPI): Binary Search and Two-Pointer Precomputation

This module formalizes:
1. Per-job binary search `FindPredecessor` (`main.tex`, Algorithm 1 lines 79–82 and Algorithm 2
   lines 217–220) via `Cslib.Algorithms.Lean.lowerBound` and `Cslib.Query.lowerBoundQ`, together
   with its `Nat.log 2 n + 1` query/time bound.
2. The predecessor monotonicity lemma `p(π(i - 1)) ≤ p(π(i))` (`main.tex`, Section 3.3,
   Maintenance proof, lines 277–282).
3. Algorithm 2 (`ComputePredecessors`, `main.tex`, lines 207–240) and its zero-binary-search
   variant (`end_index = n`, `main.tex`, line 203), both modeled in `Cslib.Algorithms.Lean.TimeM ℕ`.
4. The loop-invariant correctness proof (`main.tex`, Section 3.3, lines 267–288), the `O(n)` time
   complexity proof (`main.tex`, Section 3.3, lines 257–266), and the parallel segment
   decomposition (`main.tex`, Section 3.3, Parallelizability, lines 289–290).

## Main definitions

* `Papers.arxiv_2506_22922.findPredecessor`, `findPredecessorQ`, `findPredecessorM`:
  pure, query-monad, and `TimeM ℕ` binary search for `p(i)`.
* `Papers.arxiv_2506_22922.endsNoLaterThanStarts`: `EndsNoLaterThanStarts(k, i)`
  (`main.tex`, Algorithm 2, lines 213–216).
* `Papers.arxiv_2506_22922.scanBackM`: inner `while` loop (`main.tex`, Algorithm 2,
  lines 227–229).
* `Papers.arxiv_2506_22922.computePredecessorsRangeM`: backward two-pointer pass over a
  contiguous start-order segment `[lo, lo + count)`.
* `Papers.arxiv_2506_22922.computePredecessorsM`: Algorithm 2 (`ComputePredecessors`) with
  initial binary search `FindPredecessor(π(n))`.
* `Papers.arxiv_2506_22922.computePredecessorsNoBSM`: Algorithm 2 variant initializing
  `end_index = n` (`main.tex`, line 203).
* `Papers.arxiv_2506_22922.computePredecessorsSegmentM`: single-thread parallel segment pass
  (`main.tex`, Section 3.3, Parallelizability).

## Main results

* `Papers.arxiv_2506_22922.isPredecessor_findPredecessor`: correctness of binary search.
* `Papers.arxiv_2506_22922.countQueries_findPredecessorQ_le` and
  `Papers.arxiv_2506_22922.time_findPredecessorM_le`: `≤ Nat.log 2 n + 1` binary search cost.
* `Papers.arxiv_2506_22922.findPredecessor_mono_of_startOrder`: `p(π(i₁)) ≤ p(π(i₂))` for
  `i₁ ≤ i₂` (`main.tex`, lines 277–282).
* `Papers.arxiv_2506_22922.computePredecessorsM_correct` and
  `Papers.arxiv_2506_22922.computePredecessorsM_time_le`: full correctness and `O(n)` runtime
  of Algorithm 2.
* `Papers.arxiv_2506_22922.computePredecessorsNoBSM_correct` and
  `Papers.arxiv_2506_22922.computePredecessorsNoBSM_time_le`: full correctness and `≤ 4 * n`
  runtime with zero binary searches.
* `Papers.arxiv_2506_22922.computePredecessorsSegmentM_correct` and
  `Papers.arxiv_2506_22922.parallel_segments_correct_and_work_le`: parallel segment correctness
  and aggregate work bound `T * (Nat.log 2 n + 1) + 3 * n`.
-/

public section

namespace Papers.arxiv_2506_22922

open Cslib.Algorithms.Lean (TimeM lowerBound lowerBound_bounds lowerBound_spec)
open Cslib.Query (ProbeQuery lowerBoundQ eval_lowerBoundQ countQueries_lowerBoundQ_le)

universe u v

section BinarySearch

variable {τ : Type u} {W : Type v} {n : ℕ}

/-- Boolean threshold test on 0-based index `m` checking `e_m ≤ s_i`, returning `false` out of
bounds. When `jobs` is end-ordered, this predicate is antitone on `[0, n)`. -/
def predTest [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) (m : ℕ) : Bool :=
  if h : m < n then
    decide ((jobs ⟨m, h⟩).endTime ≤ (jobs i).startTime)
  else
    false

/-- `predTest` is antitone on `[0, hi)` whenever `jobs` is end-ordered and `hi ≤ n`. -/
theorem predTest_antitone [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) (i : Fin n) {hi : ℕ} (hhi : hi ≤ n) :
    ∀ m m', 0 ≤ m → m ≤ m' → m' < hi →
      predTest jobs i m' = true → predTest jobs i m = true := by
  intro m m' _ hmm' hm' htrue
  have hm_lt : m < n := by omega
  have hm'_lt : m' < n := by omega
  simp only [predTest, hm_lt, hm'_lt, ↓reduceDIte, decide_eq_true_eq] at htrue ⊢
  exact (hord.endTime_le (Fin.mk_le_mk.mpr hmm')).trans htrue

/-- Binary search for the 1-based predecessor index `p(i) ∈ {0, ..., i}` of job `i` over
`end_ordered` (`main.tex`, Algorithm 1 lines 79–82 and Algorithm 2 lines 217–220),
implemented via `Cslib.Algorithms.Lean.lowerBound` on `[0, i.val)`. -/
def findPredecessor [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) : ℕ :=
  lowerBound (predTest jobs i) 0 i.val

/-- Query-monad binary search for the predecessor of job `i` in `FreeM ProbeQuery ℕ`,
reusing `Cslib.Query.lowerBoundQ`. -/
def findPredecessorQ (i : Fin n) : Cslib.FreeM ProbeQuery ℕ :=
  lowerBoundQ 0 i.val

/-- Timed binary search for the predecessor of job `i` in `TimeM ℕ ℕ`, charging 1 tick per
threshold probe in `findPredecessorQ`. -/
def findPredecessorM [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) : TimeM ℕ ℕ :=
  (findPredecessorQ i).liftM fun op ↦ ⟨ProbeQuery.oracleOf (predTest jobs i) op, 1⟩

/-- Evaluating `findPredecessorQ` against the `predTest` oracle returns `findPredecessor`. -/
theorem eval_findPredecessorQ [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    (findPredecessorQ i).eval (ProbeQuery.oracleOf (predTest jobs i)) =
      findPredecessor jobs i := by
  simp only [findPredecessorQ, findPredecessor, eval_lowerBoundQ, ProbeQuery.oracleOf_probe]

/-- The return value of `findPredecessorM` equals `findPredecessor`. -/
@[simp]
theorem ret_findPredecessorM [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    (findPredecessorM jobs i).ret = findPredecessor jobs i := by
  rw [findPredecessorM, Cslib.FreeM.timeMRet_liftM]
  exact eval_findPredecessorQ jobs i

/-- The time cost of `findPredecessorM` equals the exact probe query count of
`findPredecessorQ`. -/
theorem time_findPredecessorM_eq [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    (findPredecessorM jobs i).time =
      (findPredecessorQ i).countQueries (ProbeQuery.oracleOf (predTest jobs i)) := by
  rfl

/-- Query-count bound for `findPredecessorQ`: at most `Nat.log 2 i.val + 1 ≤ Nat.log 2 n + 1`
probes (`main.tex`, Section 2.1 and Section 3.3, `O(log n)`). -/
theorem countQueries_findPredecessorQ_le (oracle : {ι : Type} → ProbeQuery ι → ι) (i : Fin n) :
    (findPredecessorQ i).countQueries oracle ≤ Nat.log 2 n + 1 := by
  have h1 := countQueries_lowerBoundQ_le oracle 0 i.val
  simp only [Nat.sub_zero] at h1
  exact h1.trans (Nat.add_le_add_right (Nat.log_mono_right i.isLt.le) 1)

/-- Time bound for `findPredecessorM`: at most `Nat.log 2 n + 1` ticks. -/
theorem time_findPredecessorM_le [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    (findPredecessorM jobs i).time ≤ Nat.log 2 n + 1 := by
  rw [time_findPredecessorM_eq]
  exact countQueries_findPredecessorQ_le _ i

/-- `findPredecessor jobs i` satisfies `findPredecessor jobs i ≤ i.val` unconditionally. -/
theorem findPredecessor_le [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    findPredecessor jobs i ≤ i.val := by
  have h := (lowerBound_bounds (predTest jobs i) 0 i.val).2
  simpa only [findPredecessor, Nat.max_eq_right (Nat.zero_le _)] using h

/-- `findPredecessor jobs i` satisfies `findPredecessor jobs i ≤ n` unconditionally. -/
theorem findPredecessor_le_n [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    findPredecessor jobs i ≤ n :=
  (findPredecessor_le jobs i).trans i.isLt.le

/-- Correctness of binary search (`main.tex`, Algorithm 1 & Algorithm 2 `FindPredecessor`):
whenever `jobs` is sorted by nondecreasing end time, `findPredecessor jobs i` satisfies
`IsPredecessor jobs i`. -/
theorem isPredecessor_findPredecessor [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) (i : Fin n) :
    IsPredecessor jobs i (findPredecessor jobs i) := by
  have hspec := lowerBound_spec (predTest jobs i) (predTest_antitone hord i i.isLt.le)
  rw [isPredecessor_iff_split hord]
  refine ⟨by simpa only [findPredecessor, Nat.max_eq_right (Nat.zero_le _)] using hspec.2.1,
    fun m hm ↦ ?_, fun m hkm hmi hle ↦ ?_⟩
  · have htrue := hspec.2.2.1 m (Nat.zero_le _) hm
    simpa only [predTest, m.isLt, ↓reduceDIte, decide_eq_true_eq] using htrue
  · have hfalse := hspec.2.2.2 m hkm hmi
    simp only [predTest, m.isLt, ↓reduceDIte, decide_eq_false_iff_not] at hfalse
    exact hfalse hle

/-- Uniqueness characterization: for end-ordered jobs, `k` satisfies `IsPredecessor jobs i k`
iff `k = findPredecessor jobs i`. -/
theorem isPredecessor_iff_eq_findPredecessor [Preorder τ] [DecidableLE τ]
    {jobs : Fin n → Job τ W} (hord : IsEndOrdered jobs) (i : Fin n) (k : ℕ) :
    IsPredecessor jobs i k ↔ k = findPredecessor jobs i :=
  ⟨fun hk ↦ hk.unique (isPredecessor_findPredecessor hord i),
   fun hk ↦ hk ▸ isPredecessor_findPredecessor hord i⟩

/-- For end-ordered valid jobs, `findPredecessor` over `[0, i.val)` agrees with binary search
over the full range `[0, n)`. -/
theorem findPredecessor_eq_lowerBound_full [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid) (i : Fin n) :
    findPredecessor jobs i = lowerBound (predTest jobs i) 0 n := by
  have hspec := lowerBound_spec (predTest jobs i) (predTest_antitone hord i le_rfl)
  symm
  apply (isPredecessor_iff_eq_findPredecessor hord i _).mp
  rw [isPredecessor_iff_global_split hord hval]
  refine ⟨by simpa only [Nat.max_eq_right (Nat.zero_le _)] using hspec.2.1,
    fun m hm ↦ ?_, fun m hm hle ↦ ?_⟩
  · have htrue := hspec.2.2.1 m (Nat.zero_le _) hm
    simpa only [predTest, m.isLt, ↓reduceDIte, decide_eq_true_eq] using htrue
  · have hfalse := hspec.2.2.2 m hm m.isLt
    simp only [predTest, m.isLt, ↓reduceDIte, decide_eq_false_iff_not] at hfalse
    exact hfalse hle

/-- **Key Predecessor Monotonicity Lemma** (`main.tex`, Section 3.3, Maintenance proof,
lines 277–282): if `jobs` is end-ordered with valid positive-duration intervals and `π` is a
start-order permutation, then `i ↦ p(π(i))` is monotone nondecreasing:
`i₁ ≤ i₂ → p(π(i₁)) ≤ p(π(i₂))`. -/
theorem findPredecessor_mono_of_startOrder [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) :
    Monotone fun i : Fin n ↦ findPredecessor jobs (π i) := by
  intro i₁ i₂ hle
  -- Follow the proof by contradiction in main.tex lines 278–282.
  by_contra hlt
  have hgt : findPredecessor jobs (π i₂) < findPredecessor jobs (π i₁) :=
    Nat.lt_of_not_ge hlt
  have hpos : 0 < findPredecessor jobs (π i₁) := by omega
  have hpred₁ := isPredecessor_findPredecessor hord (π i₁)
  have hpred₂ := isPredecessor_findPredecessor hord (π i₂)
  have hkn : findPredecessor jobs (π i₁) - 1 < n := by
    have := findPredecessor_le_n jobs (π i₁)
    omega
  let k : Fin n := ⟨findPredecessor jobs (π i₁) - 1, hkn⟩
  -- Job `p(π(i₁))` ends no later than job `π(i₁)` starts, which starts no later than `π(i₂)`.
  have hk_le_s₁ : (jobs k).endTime ≤ (jobs (π i₁)).startTime :=
    hpred₁.endTime_pred_le hpos hkn
  have hs₁_le_s₂ : (jobs (π i₁)).startTime ≤ (jobs (π i₂)).startTime :=
    hstart.startTime_le hle
  have hk_le_s₂ : (jobs k).endTime ≤ (jobs (π i₂)).startTime := hk_le_s₁.trans hs₁_le_s₂
  -- By the global split characterization, `k < p(π(i₂))`, contradicting `p(π(i₂)) < p(π(i₁))`.
  have hk_lt : k.val < findPredecessor jobs (π i₂) :=
    (hpred₂.endTime_le_startTime_iff hord hval k).mp hk_le_s₂
  dsimp [k] at hk_lt
  omega

/-- Adjacent-step corollary matching the exact formula `p(π(i - 1)) ≤ p(π(i))` in
`main.tex`, Section 3.3, line 277. -/
theorem findPredecessor_pred_le_of_startOrder [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) {i : ℕ} (hi : i + 1 < n) :
    findPredecessor jobs (π ⟨i, by omega⟩) ≤ findPredecessor jobs (π ⟨i + 1, hi⟩) :=
  findPredecessor_mono_of_startOrder hord hval hstart (Fin.mk_le_mk.mpr (Nat.le_succ i))

end BinarySearch

section Algorithm2

variable {τ : Type u} {W : Type v} {n : ℕ}

/-- `EndsNoLaterThanStarts(k, i)` (`main.tex`, Algorithm 2, lines 213–216):
checks whether 1-based job `k` (index `k - 1`) ends no later than job `i` starts. -/
def endsNoLaterThanStarts [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (k : ℕ) (i : Fin n) : Bool :=
  if h : 1 ≤ k ∧ k - 1 < n then
    decide ((jobs ⟨k - 1, h.2⟩).endTime ≤ (jobs i).startTime)
  else
    false

/-- Evaluation equation for `endsNoLaterThanStarts` at a valid 1-based index `k + 1` (`k < n`). -/
@[simp]
theorem endsNoLaterThanStarts_succ [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    {k : ℕ} (hk : k < n) (i : Fin n) :
    endsNoLaterThanStarts jobs (k + 1) i =
      decide ((jobs ⟨k, hk⟩).endTime ≤ (jobs i).startTime) := by
  simp [endsNoLaterThanStarts, hk]

/-- Inner `while` loop of Algorithm 2 (`main.tex`, lines 227–229): decrements `end_index` while
`end_index ≥ 1` and `¬ EndsNoLaterThanStarts(end_index, i)`. Charges 1 tick per guard evaluation
(one tick per decrement plus one tick for the terminating check). -/
def scanBackM [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    ℕ → TimeM ℕ ℕ
  | 0 => do
    TimeM.tick 1
    pure 0
  | k + 1 => do
    TimeM.tick 1
    if endsNoLaterThanStarts jobs (k + 1) i then
      pure (k + 1)
    else
      scanBackM jobs i k

/-- Base equation for `scanBackM` at `0`. -/
@[simp]
theorem scanBackM_zero [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) :
    (scanBackM jobs i 0).ret = 0 := by
  simp [scanBackM]

/-- Step equation for `scanBackM` at `k + 1`. -/
@[simp]
theorem scanBackM_succ [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n) (k : ℕ) :
    (scanBackM jobs i (k + 1)).ret =
      if endsNoLaterThanStarts jobs (k + 1) i then k + 1 else (scanBackM jobs i k).ret := by
  simp [scanBackM]
  split_ifs <;> rfl

/-- `scanBackM` never increases `end_index` (monotonic backward scan). -/
theorem scanBackM_ret_le [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n)
    (endIdx : ℕ) :
    (scanBackM jobs i endIdx).ret ≤ endIdx := by
  induction endIdx with
  | zero => simp [scanBackM]
  | succ k ih =>
    simp only [scanBackM, TimeM.ret_bind]
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ k)

/-- Exact step count of `scanBackM`: `(endIdx - ret) + 1` (each decrement takes 1 tick, plus
1 tick for the final loop-exit check). -/
theorem scanBackM_time_eq [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W) (i : Fin n)
    (endIdx : ℕ) :
    (scanBackM jobs i endIdx).time = endIdx - (scanBackM jobs i endIdx).ret + 1 := by
  induction endIdx with
  | zero => simp [scanBackM]
  | succ k ih =>
    simp only [scanBackM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
    split_ifs with h
    · simp
    · have hle := scanBackM_ret_le jobs i k
      rw [ih]
      omega

/-- Exact decrement count of `scanBackM`: when `endIdx = findPredecessor jobs i`, the inner
loop performs **zero** decrements and exits in 1 tick (`main.tex`, Section 3.3, Base Case,
line 274). -/
theorem scanBackM_at_findPredecessor [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) (i : Fin n) :
    (scanBackM jobs i (findPredecessor jobs i)).ret = findPredecessor jobs i ∧
    (scanBackM jobs i (findPredecessor jobs i)).time = 1 := by
  have hpred := isPredecessor_findPredecessor hord i
  cases h : findPredecessor jobs i with
  | zero =>
    simp [scanBackM]
  | succ k =>
    have hkn : k < n := by
      have := findPredecessor_le_n jobs i
      omega
    have hle : (jobs ⟨k, hkn⟩).endTime ≤ (jobs i).startTime := by
      have h' := hpred.endTime_pred_le (by omega) (by omega)
      simpa only [h, Nat.add_sub_cancel] using h'
    have htest : endsNoLaterThanStarts jobs (k + 1) i = true := by
      simp [endsNoLaterThanStarts, hkn, hle]
    simp [scanBackM, htest]

/-- Correctness of the backward linear scan (`main.tex`, Section 3.3, lines 205 and 284):
starting from any `endIdx` with `p(i) ≤ endIdx ≤ n`, `scanBackM` terminates at `p(i)`. -/
theorem scanBackM_ret_eq_findPredecessor [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid) (i : Fin n)
    {endIdx : ℕ} (hge : findPredecessor jobs i ≤ endIdx) (hle : endIdx ≤ n) :
    (scanBackM jobs i endIdx).ret = findPredecessor jobs i := by
  have hpred := isPredecessor_findPredecessor hord i
  induction endIdx with
  | zero =>
    simp only [scanBackM, TimeM.ret_bind, TimeM.ret_pure]
    omega
  | succ k ih =>
    have hkn : k < n := by omega
    simp only [scanBackM, TimeM.ret_bind]
    by_cases htest : endsNoLaterThanStarts jobs (k + 1) i = true
    · simp only [htest, ↓reduceIte, TimeM.ret_pure]
      simp only [endsNoLaterThanStarts, Nat.le_add_left, Nat.add_sub_cancel, hkn, and_self,
        ↓reduceDIte, decide_eq_true_eq] at htest
      have hk_lt : k < findPredecessor jobs i :=
        (hpred.endTime_le_startTime_iff hord hval ⟨k, hkn⟩).mp htest
      omega
    · simp only [htest]
      simp only [endsNoLaterThanStarts, Nat.le_add_left, Nat.add_sub_cancel, hkn, and_self,
        ↓reduceDIte, decide_eq_true_eq] at htest
      have hk_ge : findPredecessor jobs i ≤ k := by
        by_contra hlt
        have hk_lt : k < findPredecessor jobs i := Nat.lt_of_not_ge hlt
        exact htest ((hpred.endTime_le_startTime_iff hord hval ⟨k, hkn⟩).mpr hk_lt)
      exact ih hk_ge (by omega)

/-- Outer `for` loop of Algorithm 2 (`main.tex`, lines 226–236) restricted to a contiguous
start-order range `[lo, lo + count)` traversed backward from `lo + count - 1` down to `lo`.
When `endIdx'` hits `0`, the loop breaks immediately (`main.tex`, lines 230–233), leaving all
remaining entries untouched. Each reached outer iteration charges 1 tick in addition to the
`scanBackM` ticks. -/
def computePredecessorsRangeM [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) (lo : ℕ) :
    (count : ℕ) → (lo + count ≤ n) → ℕ → Vector ℕ n → TimeM ℕ (Vector ℕ n)
  | 0, _, _, p => pure p
  | c + 1, hbound, endIdx, p => do
    let idx : Fin n := ⟨lo + c, by omega⟩
    let endIdx' ← scanBackM jobs (π idx) endIdx
    TimeM.tick 1
    if endIdx' = 0 then
      pure p
    else
      computePredecessorsRangeM jobs π lo c (by omega) endIdx' (p.set (π idx).val endIdx')

/-- Base equation for `computePredecessorsRangeM` on an empty segment (`count = 0`). -/
@[simp]
theorem computePredecessorsRangeM_zero [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) (lo : ℕ) (hbound : lo + 0 ≤ n) (endIdx : ℕ) (p : Vector ℕ n) :
    (computePredecessorsRangeM jobs π lo 0 hbound endIdx p).ret = p := by
  rfl

/-- Step equation for `computePredecessorsRangeM` on a nonempty segment (`count = c + 1`). -/
theorem computePredecessorsRangeM_succ [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) (lo c : ℕ) (hbound : lo + (c + 1) ≤ n) (endIdx : ℕ)
    (p : Vector ℕ n) :
    (computePredecessorsRangeM jobs π lo (c + 1) hbound endIdx p).ret =
      let idx : Fin n := ⟨lo + c, by omega⟩
      let endIdx' := (scanBackM jobs (π idx) endIdx).ret
      if endIdx' = 0 then p
      else (computePredecessorsRangeM jobs π lo c (by omega) endIdx'
        (p.set (π idx).val endIdx')).ret := by
  rw [computePredecessorsRangeM]
  simp only [TimeM.ret_bind]
  split_ifs <;> rfl

/-- **Loop Invariant and Correctness of the Backward Two-Pointer Pass**
(`main.tex`, Section 3.3, Loop Invariant, Maintenance, and Termination, lines 267–288):
starting with `endIdx` at or above `p(π(lo + count - 1))` and `p` zeroed on
`{π(s) | s ∈ [lo, lo + count)}`, `computePredecessorsRangeM` writes the exact predecessor
`p(π(s))` for every `s ∈ [lo, lo + count)` and leaves all entries outside the segment
unchanged. -/
theorem computePredecessorsRangeM_spec [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) (lo count : ℕ) (hbound : lo + count ≤ n)
    (endIdx : ℕ) (p : Vector ℕ n) (hend_le : endIdx ≤ n)
    (hinv : ∀ hpos : 0 < count,
      findPredecessor jobs (π ⟨lo + count - 1, by omega⟩) ≤ endIdx)
    (hzero : ∀ s : Fin n, lo ≤ s.val → s.val < lo + count → p[(π s).val] = 0) :
    let res := (computePredecessorsRangeM jobs π lo count hbound endIdx p).ret
    (∀ s : Fin n, lo ≤ s.val → s.val < lo + count →
      res[(π s).val] = findPredecessor jobs (π s)) ∧
    (∀ s : Fin n, (s.val < lo ∨ lo + count ≤ s.val) →
      res[(π s).val] = p[(π s).val]) := by
  induction count generalizing endIdx p with
  | zero =>
    refine ⟨fun s hs1 hs2 ↦ by omega, fun s _ ↦ rfl⟩
  | succ c ih =>
    have hge_idx : findPredecessor jobs (π ⟨lo + c, by omega⟩) ≤ endIdx := by
      have h0 := hinv (Nat.succ_pos c)
      have hfin : (⟨lo + (c + 1) - 1, by omega⟩ : Fin n) = ⟨lo + c, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel (lo + c) 1)
      rwa [hfin] at h0
    have hscan : (scanBackM jobs (π ⟨lo + c, by omega⟩) endIdx).ret =
        findPredecessor jobs (π ⟨lo + c, by omega⟩) :=
      scanBackM_ret_eq_findPredecessor hord hval (π ⟨lo + c, by omega⟩) hge_idx hend_le
    change (∀ s : Fin n, lo ≤ s.val → s.val < lo + (c + 1) →
        (computePredecessorsRangeM jobs π lo (c + 1) hbound endIdx p).ret[(π s).val] =
          findPredecessor jobs (π s)) ∧
      (∀ s : Fin n, (s.val < lo ∨ lo + (c + 1) ≤ s.val) →
        (computePredecessorsRangeM jobs π lo (c + 1) hbound endIdx p).ret[(π s).val] =
          p[(π s).val])
    rw [computePredecessorsRangeM]
    simp only [TimeM.ret_bind, hscan]
    by_cases h0 : findPredecessor jobs (π ⟨lo + c, by omega⟩) = 0
    · -- Early break (`main.tex`, lines 230–233): all remaining `s ≤ idx` also have `p(π(s)) = 0`.
      simp only [h0, ↓reduceIte, TimeM.ret_pure]
      refine ⟨fun s hs1 hs2 ↦ ?_, fun _ _ ↦ trivial⟩
      have hs_le : s ≤ ⟨lo + c, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      have hmono : findPredecessor jobs (π s) ≤
          findPredecessor jobs (π ⟨lo + c, by omega⟩) :=
        findPredecessor_mono_of_startOrder hord hval hstart hs_le
      rw [hzero s hs1 hs2]
      omega
    · -- Assign `p[π(idx)] ← endIdx'` and maintain the invariant for `c`.
      simp only [h0, ↓reduceIte]
      set idx : Fin n := ⟨lo + c, by omega⟩
      set endIdx' := findPredecessor jobs (π idx)
      set p₁ := p.set (π idx).val endIdx'
      have hend'_le : endIdx' ≤ n := findPredecessor_le_n jobs (π idx)
      have hinv' : ∀ hpos : 0 < c,
          findPredecessor jobs (π ⟨lo + c - 1, by omega⟩) ≤ endIdx' := by
        intro hpos
        have hle_fin : (⟨lo + c - 1, by omega⟩ : Fin n) ≤ idx :=
          Fin.mk_le_mk.mpr (by omega)
        exact findPredecessor_mono_of_startOrder hord hval hstart hle_fin
      have hzero' : ∀ s : Fin n, lo ≤ s.val → s.val < lo + c → p₁[(π s).val] = 0 := by
        intro s hs1 hs2
        have hne : (π idx).val ≠ (π s).val := by
          intro heq
          have hseq : idx = s := π.injective (Fin.ext heq)
          have hvaleq : lo + c = s.val := congrArg Fin.val hseq
          omega
        simp only [p₁, Vector.getElem_set, hne, ↓reduceIte]
        exact hzero s hs1 (by omega)
      obtain ⟨hseg, hframe⟩ := ih (by omega) endIdx' p₁ hend'_le hinv' hzero'
      refine ⟨fun s hs1 hs2 ↦ ?_, fun s hout ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs2) with hlt | heq
        · exact hseg s hs1 hlt
        · have hs_eq : s = idx := Fin.ext heq
          rw [hs_eq, hframe idx (Or.inr (by dsimp [idx]; omega))]
          simp only [p₁, Vector.getElem_set_self, endIdx']
      · have hout' : s.val < lo ∨ lo + c ≤ s.val := by omega
        rw [hframe s hout']
        have hne : (π idx).val ≠ (π s).val := by
          intro heq
          have hseq : idx = s := π.injective (Fin.ext heq)
          have hvaleq : lo + c = s.val := congrArg Fin.val hseq
          omega
        simp only [p₁, Vector.getElem_set, hne, ↓reduceIte]

/-- **Exact Linear Time Bound for `computePredecessorsRangeM`** (`main.tex`, Section 3.3,
Time Complexity, lines 257–266):
the total cost across the nested `while` and `for` loops is at most `endIdx + 2 * count`.
In particular, the combined number of `start_index` and `end_index` decrements is at most
`endIdx + count ≤ 2 * n`. -/
theorem computePredecessorsRangeM_time_le [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) (lo count : ℕ) (hbound : lo + count ≤ n)
    (endIdx : ℕ) (p : Vector ℕ n) :
    (computePredecessorsRangeM jobs π lo count hbound endIdx p).time ≤ endIdx + 2 * count := by
  induction count generalizing endIdx p with
  | zero =>
    simp [computePredecessorsRangeM]
  | succ c ih =>
    rw [computePredecessorsRangeM]
    have hle := scanBackM_ret_le jobs (π ⟨lo + c, by omega⟩) endIdx
    have htime := scanBackM_time_eq jobs (π ⟨lo + c, by omega⟩) endIdx
    simp only [TimeM.time_bind, TimeM.time_tick, htime]
    split_ifs with h0
    · simp only [TimeM.time_pure]
      omega
    · have hrec := ih (by omega) (scanBackM jobs (π ⟨lo + c, by omega⟩) endIdx).ret
        (p.set (π ⟨lo + c, by omega⟩).val (scanBackM jobs (π ⟨lo + c, by omega⟩) endIdx).ret)
      omega

/-- **Tight Segment Time Bound**: when `lb` is a lower bound on the predecessors of all indices
in `[lo, lo + count)` (for instance `lb = p(π(lo))`), the inner pointer never drops below `lb`,
so the total time of `computePredecessorsRangeM` is at most `(endIdx - lb) + 2 * count`. -/
theorem computePredecessorsRangeM_time_le_sub [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) (lo count : ℕ) (hbound : lo + count ≤ n)
    (endIdx lb : ℕ) (p : Vector ℕ n) (hend_le : endIdx ≤ n)
    (hinv : ∀ hpos : 0 < count,
      findPredecessor jobs (π ⟨lo + count - 1, by omega⟩) ≤ endIdx)
    (hlb : ∀ s : Fin n, lo ≤ s.val → s.val < lo + count →
      lb ≤ findPredecessor jobs (π s)) :
    (computePredecessorsRangeM jobs π lo count hbound endIdx p).time ≤
      (endIdx - lb) + 2 * count := by
  induction count generalizing endIdx p with
  | zero =>
    simp [computePredecessorsRangeM]
  | succ c ih =>
    have hge_idx : findPredecessor jobs (π ⟨lo + c, by omega⟩) ≤ endIdx := by
      have h0 := hinv (Nat.succ_pos c)
      have hfin : (⟨lo + (c + 1) - 1, by omega⟩ : Fin n) = ⟨lo + c, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel (lo + c) 1)
      rwa [hfin] at h0
    have hscan : (scanBackM jobs (π ⟨lo + c, by omega⟩) endIdx).ret =
        findPredecessor jobs (π ⟨lo + c, by omega⟩) :=
      scanBackM_ret_eq_findPredecessor hord hval (π ⟨lo + c, by omega⟩) hge_idx hend_le
    have htime := scanBackM_time_eq jobs (π ⟨lo + c, by omega⟩) endIdx
    have hlb_idx : lb ≤ findPredecessor jobs (π ⟨lo + c, by omega⟩) :=
      hlb ⟨lo + c, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rw [computePredecessorsRangeM]
    simp only [TimeM.time_bind, TimeM.time_tick, htime, hscan]
    split_ifs with h0
    · simp only [TimeM.time_pure]
      omega
    · have hrec := ih (by omega) (findPredecessor jobs (π ⟨lo + c, by omega⟩))
        (p.set (π ⟨lo + c, by omega⟩).val (findPredecessor jobs (π ⟨lo + c, by omega⟩)))
        (findPredecessor_le_n jobs (π ⟨lo + c, by omega⟩))
        (fun hpos ↦ findPredecessor_mono_of_startOrder hord hval hstart
          (Fin.mk_le_mk.mpr (by omega)))
        (fun s hs1 hs2 ↦ hlb s hs1 (by omega))
      omega

/-- **Algorithm 2 (`ComputePredecessors`, `main.tex`, lines 222–238)**:
initializes `p[0..n-1] ← 0`, initializes `end_index ← FindPredecessor(π(n - 1))` using one
binary search (when `n ≥ 1`), and runs the backward two-pointer pass over `[0, n)`.
Includes `n` ticks for initializing the array `p` of length `n`. -/
def computePredecessorsM [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) : TimeM ℕ (Vector ℕ n) :=
  match n with
  | 0 => pure (Vector.replicate 0 0)
  | m + 1 => do
    TimeM.tick (m + 1)
    let endInit ← findPredecessorM jobs (π ⟨m, by omega⟩)
    computePredecessorsRangeM jobs π 0 (m + 1) (by omega) endInit (Vector.replicate (m + 1) 0)

/-- Expansion of `(computePredecessorsM jobs π).ret` for nonempty job arrays (`n = m + 1`). -/
theorem computePredecessorsM_succ_ret [LE τ] [DecidableLE τ] {m : ℕ}
    (jobs : Fin (m + 1) → Job τ W) (π : Equiv.Perm (Fin (m + 1))) :
    (computePredecessorsM jobs π).ret =
      (computePredecessorsRangeM jobs π 0 (m + 1) (by omega)
        (findPredecessor jobs (π ⟨m, by omega⟩)) (Vector.replicate (m + 1) 0)).ret := by
  simp only [computePredecessorsM, TimeM.ret_bind, ret_findPredecessorM]

/-- **Algorithm 2 Alternative (`main.tex`, line 203)**: initializes `end_index = n` directly
with **zero** binary searches, then runs the same backward two-pointer pass over `[0, n)`.
Handles `n = 0` uniformly. -/
def computePredecessorsNoBSM [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) : TimeM ℕ (Vector ℕ n) := do
  TimeM.tick n
  computePredecessorsRangeM jobs π 0 n (by omega) n (Vector.replicate n 0)

/-- **Correctness of Algorithm 2 (`ComputePredecessors`)** (`main.tex`, Section 3.3, lines
267–288): for every job `j : Fin n`, `(computePredecessorsM jobs π).ret[j.val]` equals
`findPredecessor jobs j` (and satisfies `IsPredecessor jobs j`). -/
theorem computePredecessorsM_correct [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) (j : Fin n) :
    (computePredecessorsM jobs π).ret[j.val] = findPredecessor jobs j := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    simp only [computePredecessorsM, TimeM.ret_bind, ret_findPredecessorM]
    have hspec := computePredecessorsRangeM_spec hord hval hstart 0 (m + 1) (by omega)
      (findPredecessor jobs (π ⟨m, by omega⟩)) (Vector.replicate (m + 1) 0)
      (findPredecessor_le_n jobs _)
      (fun _ ↦ by
        have hfin : (⟨0 + (m + 1) - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin])
      (fun s _ _ ↦ by simp)
    have h := hspec.1 (π.symm j) (Nat.zero_le _)
      (by simpa only [Nat.zero_add] using (π.symm j).isLt)
    simpa only [Equiv.apply_symm_apply] using h

/-- `IsPredecessor` formulation of Algorithm 2 correctness. -/
theorem isPredecessor_computePredecessorsM [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) (j : Fin n) :
    IsPredecessor jobs j (computePredecessorsM jobs π).ret[j.val] := by
  rw [computePredecessorsM_correct hord hval hstart j]
  exact isPredecessor_findPredecessor hord j

/-- **Time Complexity of Algorithm 2** (`main.tex`, Section 3.3, lines 257–266):
at most `(Nat.log 2 n + 1)` ticks for the single initial binary search plus `4 * n` ticks
(`n` array init + `≤ 3 * n` two-pointer pass), hence strictly `O(n)` (`≤ 5 * n + 1`). -/
theorem computePredecessorsM_time_le_detailed [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) :
    (computePredecessorsM jobs π).time ≤ (Nat.log 2 n + 1) + 4 * n := by
  cases n with
  | zero =>
    simp [computePredecessorsM]
  | succ m =>
    simp only [computePredecessorsM, TimeM.time_bind, TimeM.time_tick, ret_findPredecessorM]
    have hbs := time_findPredecessorM_le jobs (π ⟨m, by omega⟩)
    have hrange := computePredecessorsRangeM_time_le jobs π 0 (m + 1) (by omega)
      (findPredecessor jobs (π ⟨m, by omega⟩)) (Vector.replicate (m + 1) 0)
    have hle := findPredecessor_le_n jobs (π ⟨m, by omega⟩)
    omega

/-- Pure linear `O(n)` time bound for Algorithm 2 (`Nat.log 2 n ≤ n`). -/
theorem computePredecessorsM_time_le [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) :
    (computePredecessorsM jobs π).time ≤ 5 * n + 1 := by
  have h1 := computePredecessorsM_time_le_detailed jobs π
  have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

/-- **Correctness of the zero-binary-search Algorithm 2 variant** (`main.tex`, line 203). -/
theorem computePredecessorsNoBSM_correct [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) (j : Fin n) :
    (computePredecessorsNoBSM jobs π).ret[j.val] = findPredecessor jobs j := by
  simp only [computePredecessorsNoBSM, TimeM.ret_bind]
  have hspec := computePredecessorsRangeM_spec hord hval hstart 0 n (by omega)
    n (Vector.replicate n 0) le_rfl
    (fun _ ↦ findPredecessor_le_n jobs _)
    (fun s _ _ ↦ by simp)
  have h := hspec.1 (π.symm j) (Nat.zero_le _) (by simpa only [Nat.zero_add] using (π.symm j).isLt)
  simpa only [Equiv.apply_symm_apply] using h

/-- **Time Complexity of the zero-binary-search Algorithm 2 variant**: strictly `≤ 4 * n`
ticks (`n` init + `≤ 3 * n` two-pointer pass) with zero binary searches. -/
theorem computePredecessorsNoBSM_time_le [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) :
    (computePredecessorsNoBSM jobs π).time ≤ 4 * n := by
  simp only [computePredecessorsNoBSM, TimeM.time_bind, TimeM.time_tick]
  have hrange := computePredecessorsRangeM_time_le jobs π 0 n (by omega) n (Vector.replicate n 0)
  omega

end Algorithm2

section ParallelSegments

variable {τ : Type u} {W : Type v} {n : ℕ}

/-- Telescoping sum of adjacent differences of any monotone function `Fin (m + 1) → ℕ`. -/
private lemma sum_sub_monotone :
    ∀ (m : ℕ) (f : Fin (m + 1) → ℕ), Monotone f →
      ∑ t : Fin m, (f t.succ - f t.castSucc) = f (Fin.last m) - f 0
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [Fin.sum_univ_castSucc]
    have h1 := sum_sub_monotone m (fun i ↦ f i.castSucc)
      (fun i j hij ↦ hf (Fin.castSucc_le_castSucc_iff.mpr hij))
    have h2 : f 0 ≤ f (Fin.last m).castSucc := hf (Fin.zero_le _)
    have h3 : f (Fin.last m).castSucc ≤ f (Fin.last (m + 1)) := hf (Fin.le_last _)
    have heq : ∀ x : Fin m, x.castSucc.succ = x.succ.castSucc := fun _ ↦ rfl
    change (∑ x : Fin m, (f x.castSucc.succ - f x.castSucc.castSucc)) +
      (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) = f (Fin.last (m + 1)) - f 0
    simp_rw [heq]
    rw [h1, Fin.castSucc_zero]
    omega

/-- Single-thread parallel worker for a contiguous start-order segment `[lo, hi)`
(`main.tex`, Section 3.3, Parallelizability, lines 289–290): performs one binary search
to initialize `end_index ← FindPredecessor(π(hi - 1))`, then scans backward over `[lo, hi)`. -/
def computePredecessorsSegmentM [LE τ] [DecidableLE τ] (jobs : Fin n → Job τ W)
    (π : Equiv.Perm (Fin n)) (lo hi : ℕ) (hhi : hi ≤ n) : TimeM ℕ (Vector ℕ n) :=
  if hlt : lo < hi then do
    let endInit ← findPredecessorM jobs (π ⟨hi - 1, by omega⟩)
    computePredecessorsRangeM jobs π lo (hi - lo) (by omega) endInit (Vector.replicate n 0)
  else
    pure (Vector.replicate n 0)

/-- Correctness of a single parallel segment worker on `[lo, hi)`: every index `s ∈ [lo, hi)`
receives its exact predecessor `findPredecessor jobs (π s)`. -/
theorem computePredecessorsSegmentM_correct [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) {lo hi : ℕ} (hhi : hi ≤ n)
    {s : Fin n} (hs1 : lo ≤ s.val) (hs2 : s.val < hi) :
    (computePredecessorsSegmentM jobs π lo hi hhi).ret[(π s).val] =
      findPredecessor jobs (π s) := by
  have hlt : lo < hi := by omega
  simp only [computePredecessorsSegmentM, hlt, ↓reduceDIte, TimeM.ret_bind, ret_findPredecessorM]
  have hspec := computePredecessorsRangeM_spec hord hval hstart lo (hi - lo) (by omega)
    (findPredecessor jobs (π ⟨hi - 1, by omega⟩)) (Vector.replicate n 0)
    (findPredecessor_le_n jobs _)
    (fun _ ↦ by
      have hfin : (⟨lo + (hi - lo) - 1, by omega⟩ : Fin n) = ⟨hi - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin])
    (fun _ _ _ ↦ by simp)
  exact hspec.1 s hs1 (by omega)

/-- Per-thread time bound for a parallel segment `[lo, hi)` (`lo < hi`):
one binary search (`≤ Nat.log 2 n + 1`) plus at most
`(p(π(hi - 1)) - p(π(lo))) + 2 * (hi - lo)` ticks. -/
theorem computePredecessorsSegmentM_time_le [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ n) :
    (computePredecessorsSegmentM jobs π lo hi hhi).time ≤
      (Nat.log 2 n + 1) +
      (findPredecessor jobs (π ⟨hi - 1, by omega⟩) - findPredecessor jobs (π ⟨lo, by omega⟩)) +
      2 * (hi - lo) := by
  simp only [computePredecessorsSegmentM, hlt, ↓reduceDIte, TimeM.time_bind, ret_findPredecessorM]
  have hbs := time_findPredecessorM_le jobs (π ⟨hi - 1, by omega⟩)
  have hrange := computePredecessorsRangeM_time_le_sub hord hval hstart lo (hi - lo) (by omega)
    (findPredecessor jobs (π ⟨hi - 1, by omega⟩))
    (findPredecessor jobs (π ⟨lo, by omega⟩))
    (Vector.replicate n 0)
    (findPredecessor_le_n jobs _)
    (fun _ ↦ by
      have hfin : (⟨lo + (hi - lo) - 1, by omega⟩ : Fin n) = ⟨hi - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin])
    (fun s hs1 _ ↦ findPredecessor_mono_of_startOrder hord hval hstart (Fin.mk_le_mk.mpr hs1))
  omega

/-- **Aggregate Parallel Partition Theorem** (`main.tex`, Section 3.3, Parallelizability,
lines 289–290): for any partition of `[0, n)` into `T` contiguous start-order segments given
by monotone breakpoints `0 = b 0 ≤ b 1 ≤ ... ≤ b T = n`, the `T` independent segment workers
recover every job's exact predecessor, and their combined work across all `T` threads is at most
`T * (Nat.log 2 n + 1) + 3 * n`. -/
theorem parallel_segments_correct_and_work_le [Preorder τ] [DecidableLE τ] {jobs : Fin n → Job τ W}
    {π : Equiv.Perm (Fin n)} (hord : IsEndOrdered jobs) (hval : ∀ j, (jobs j).Valid)
    (hstart : IsStartOrderPerm jobs π) {T : ℕ} (b : Fin (T + 1) → ℕ)
    (hb0 : b 0 = 0) (hbT : b ⟨T, Nat.lt_succ_self T⟩ = n) (hb_mono : Monotone b) :
    (∀ j : Fin n, ∃ t : Fin T,
      b t.castSucc ≤ (π.symm j).val ∧ (π.symm j).val < b t.succ ∧
      (computePredecessorsSegmentM jobs π (b t.castSucc) (b t.succ)
        (hbT ▸ hb_mono (Fin.le_last _))).ret[j.val] = findPredecessor jobs j) ∧
    (∑ t : Fin T,
      (computePredecessorsSegmentM jobs π (b t.castSucc) (b t.succ)
        (hbT ▸ hb_mono (Fin.le_last _))).time) ≤
      T * (Nat.log 2 n + 1) + 3 * n := by
  classical
  have hb_le_n : ∀ k : Fin (T + 1), b k ≤ n := fun k ↦ hbT ▸ hb_mono (Fin.le_last k)
  constructor
  · intro j
    have hex : ∃ t : Fin T, b t.castSucc ≤ (π.symm j).val ∧ (π.symm j).val < b t.succ := by
      have hj : (π.symm j).val < b ⟨T, Nat.lt_succ_self T⟩ := by rw [hbT]; exact (π.symm j).isLt
      have hne : ∃ k : ℕ, ∃ hk : k ≤ T, (π.symm j).val < b ⟨k, by omega⟩ := ⟨T, le_rfl, hj⟩
      let k := Nat.find hne
      obtain ⟨hk_le, hk_lt⟩ := Nat.find_spec hne
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hbk : b ⟨k, by omega⟩ = 0 := by
          convert hb0 using 2
          exact Fin.ext hk0
        have hk_lt' : (π.symm j).val < b ⟨k, by omega⟩ := hk_lt
        omega
      refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
      · by_contra hgt
        have hlt_prev : (π.symm j).val < b ⟨k - 1, by omega⟩ := Nat.lt_of_not_ge hgt
        exact Nat.find_min hne (by omega : k - 1 < k) ⟨by omega, hlt_prev⟩
      · convert hk_lt using 2
        exact Fin.ext (by dsimp; omega)
    rcases hex with ⟨t, ht1, ht2⟩
    refine ⟨t, ht1, ht2, ?_⟩
    have hc := computePredecessorsSegmentM_correct hord hval hstart (hb_le_n t.succ) ht1 ht2
    simpa only [Equiv.apply_symm_apply] using hc
  · let g : Fin (T + 1) → ℕ := fun k ↦
      if h : b k = 0 then 0
      else findPredecessor jobs (π ⟨b k - 1, by have := hb_le_n k; omega⟩)
    have hg_mono : Monotone g := by
      intro i j hij
      have hbij : b i ≤ b j := hb_mono hij
      dsimp only [g]
      split_ifs with hi hj hj
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · exact findPredecessor_mono_of_startOrder hord hval hstart (Fin.mk_le_mk.mpr (by omega))
    have hpt : ∀ t : Fin T,
        (computePredecessorsSegmentM jobs π (b t.castSucc) (b t.succ)
          (hb_le_n t.succ)).time ≤
        (Nat.log 2 n + 1) + (g t.succ - g t.castSucc) + 2 * (b t.succ - b t.castSucc) := by
      intro t
      by_cases hlt : b t.castSucc < b t.succ
      · have hseg := computePredecessorsSegmentM_time_le hord hval hstart hlt (hb_le_n t.succ)
        have hpos_hi : b t.succ ≠ 0 := by omega
        have hgs : g t.succ =
            findPredecessor jobs (π ⟨b t.succ - 1, by have := hb_le_n t.succ; omega⟩) := by
          dsimp only [g]
          exact dite_eq_right hpos_hi
        have hgc_le : g t.castSucc ≤
            findPredecessor jobs (π ⟨b t.castSucc, by have := hb_le_n t.succ; omega⟩) := by
          dsimp only [g]
          split_ifs with h0
          · exact Nat.zero_le _
          · exact findPredecessor_mono_of_startOrder hord hval hstart
              (Fin.mk_le_mk.mpr (by omega))
        rw [hgs]
        omega
      · simp only [computePredecessorsSegmentM, hlt, ↓reduceDIte, TimeM.time_pure]
        omega
    have hsum_le :
        (∑ t : Fin T,
          (computePredecessorsSegmentM jobs π (b t.castSucc) (b t.succ)
            (hb_le_n t.succ)).time) ≤
        ∑ t : Fin T, ((Nat.log 2 n + 1) + (g t.succ - g t.castSucc) +
          2 * (b t.succ - b t.castSucc)) :=
      Finset.sum_le_sum fun t _ ↦ hpt t
    have htel_g : ∑ t : Fin T, (g t.succ - g t.castSucc) = g (Fin.last T) - g 0 :=
      sum_sub_monotone T g hg_mono
    have htel_b : ∑ t : Fin T, (b t.succ - b t.castSucc) = n := by
      rw [sum_sub_monotone T b hb_mono, hb0, Nat.sub_zero]
      exact hbT
    have hg_last_le : g (Fin.last T) ≤ n := by
      dsimp only [g]
      split_ifs
      · exact Nat.zero_le _
      · exact findPredecessor_le_n jobs _
    have hsplit :
        ∑ t : Fin T, ((Nat.log 2 n + 1) + (g t.succ - g t.castSucc) +
          2 * (b t.succ - b t.castSucc)) =
        T * (Nat.log 2 n + 1) + (∑ t : Fin T, (g t.succ - g t.castSucc)) +
          2 * (∑ t : Fin T, (b t.succ - b t.castSucc)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, Nat.mul_add, Nat.mul_one]
    rw [hsplit, htel_g, htel_b] at hsum_le
    omega

end ParallelSegments

end Papers.arxiv_2506_22922
