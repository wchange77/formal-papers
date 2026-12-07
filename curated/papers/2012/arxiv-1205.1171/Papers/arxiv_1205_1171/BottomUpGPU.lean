module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey M. White, Kevin A. Wortman,
   "Divide-and-Conquer 3D Convex Hulls on the GPU", arXiv:1205.1171,
   https://arxiv.org/abs/1205.1171. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1205_1171.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bottom-Up Movie Array, GPU Kernel Disjointness, Complexity, and Outer-Loop Analysis

Formalizes Section 2 (`main.tex:62–66`) and Section 3 (`main.tex:188–230`, Figures
`main_loop_figure` and `kernel_variables`) of Jeffrey M. White and Kevin A. Wortman,
*"Divide-and-Conquer 3D Convex Hulls on the GPU"* (`arXiv:1205.1171`).

## Main results

- `movieArrayMergeStep_length`, `movieArrayMergeStep_event_bound`,
  `movieArrayMergeStep_points_flatten`, `ceilingMergeRounds_eq_clog`, and
  `iterate_movieArrayMergeStep_length`: one merge step maps `m` logs of length `≤ l` to `⌈m / 2⌉`
  logs of length `≤ 2 * l`, preserving the point partition, and `⌈log₂ n⌉` steps reduce `n ≥ 1`
  logs to a single event log (`main.tex:66`).
- `totalWork_le_mul_clog` and `pow_two_parallel_span`: `O(n log n)` total work from `O(n)`
  pairwise merges (`main.tex:62–66`), and `2 * c * (n - 1)` cumulative per-thread span for
  `n = 2 ^ k` (`main.tex:284`).
- `kernelRightGroupIndex_of_even`, `kernel_point_ranges_disjoint`,
  `kernel_eventList_ranges_disjoint`, `kernel_ranges_in_bounds`, and `parallel_kernels_commute`:
  exact GPU kernel index arithmetic, disjointness and buffer safety of concurrent thread ranges,
  and order-independence / concurrency equivalence (`main.tex:66`, `main.tex:208–230`).
- `paperOuterLoop_counterexample_four` and `paperOuterLoop_pow_two_short`: formal counterexample
  showing that the literal `do { ... } while (totalMergesLeft > 1)` loop in Figure
  `main_loop_figure` (`main.tex:190–198`) terminates one round early for every power of two
  `n = 2 ^ k` (`k ≥ 2`), leaving `2` unmerged hulls instead of `1`.
- `repairedOuterLoop_pow_two_complete`: changing the guard to `while (totalMergesLeft ≥ 1)` runs
  all `k = log₂ n` rounds with thread schedule `[2^(k-1), ..., 2, 1]`, completing the final merge.
-/

public section

namespace Papers.arxiv_1205_1171

/-! ### 1. Movie Array Merge Steps & `⌈log₂ n⌉` Reduction (`main.tex:66`) -/

/-- A single merge step maps a movie array with `m` logs to one with `⌈m / 2⌉ = (m + 1) / 2`
logs (`main.tex:66`). -/
public theorem movieArrayMergeStep_length {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev) :
    ∀ M : MovieArray Ev, (movieArrayMergeStep mergeFn M).length = (M.length + 1) / 2
  | [] => by simp
  | [_] => by simp
  | _ :: _ :: rest => by
      have ih := movieArrayMergeStep_length mergeFn rest
      simp only [movieArrayMergeStep_cons_cons, List.length_cons, ih]
      omega

/-- Event-length doubling invariant (`main.tex:66`): if every entry in `M` has length `≤ l` and
`mergeFn` produces a log of length at most the sum of its input lengths (or bounded by `2 * l`),
then every entry after one merge step has length `≤ 2 * l`. -/
public theorem movieArrayMergeStep_event_bound {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev)
    {M : MovieArray Ev} {l : ℕ}
    (hM : ∀ e ∈ M, e.events.length ≤ l)
    (hmerge : ∀ e₁ e₂, e₁.events.length ≤ l → e₂.events.length ≤ l →
      (mergeFn e₁ e₂).events.length ≤ 2 * l) :
    ∀ e' ∈ movieArrayMergeStep mergeFn M, e'.events.length ≤ 2 * l := by
  match M with
  | [] => simp
  | [e] =>
      intro e' he'
      simp only [movieArrayMergeStep_singleton, List.mem_singleton] at he'
      subst he'
      have := hM e' (by simp)
      omega
  | e₁ :: e₂ :: rest =>
      intro e' he'
      simp only [movieArrayMergeStep_cons_cons, List.mem_cons] at he'
      rcases he' with rfl | hrest
      · exact hmerge e₁ e₂ (hM e₁ (by simp)) (hM e₂ (by simp))
      · exact movieArrayMergeStep_event_bound mergeFn (fun e he ↦ hM e (by simp [he])) hmerge
          e' hrest

/-- Point-slice partition preservation: if `mergeFn` concatenates the point slices of its two
inputs, `movieArrayMergeStep` preserves the flattened point list identically. -/
public theorem movieArrayMergeStep_points_flatten {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev)
    (hpts : ∀ e₁ e₂, (mergeFn e₁ e₂).points = e₁.points ++ e₂.points) :
    ∀ M : MovieArray Ev,
      (movieArrayMergeStep mergeFn M).flatMap MovieEntry.points =
        M.flatMap MovieEntry.points
  | [] => by simp
  | [_] => by simp
  | e₁ :: e₂ :: rest => by
      have ih := movieArrayMergeStep_points_flatten mergeFn hpts rest
      simp only [movieArrayMergeStep_cons_cons, List.flatMap_cons, hpts, ih, List.append_assoc]

/-- The ceiling-halving round counter `ceilingMergeRounds m` equals `Nat.clog 2 m = ⌈log₂ m⌉`
for every `m : ℕ` (`main.tex:66`). -/
public theorem ceilingMergeRounds_eq_clog (m : ℕ) :
    ceilingMergeRounds m = Nat.clog 2 m := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rw [ceilingMergeRounds_eq]
    by_cases h1 : n ≤ 1
    · simp only [h1, ↓reduceIte]
      exact (Nat.clog_of_right_le_one h1 2).symm
    · have h2 : 2 ≤ n := by omega
      simp only [h1, ↓reduceIte]
      have hlt : (n + 1) / 2 < n := by omega
      rw [ih ((n + 1) / 2) hlt, Nat.clog_of_two_le (by omega) h2]
      have hdiv : (n + 2 - 1) / 2 = (n + 1) / 2 := by omega
      rw [hdiv, Nat.add_comm]

/-- Helper: after `ceilingMergeRounds M.length` merge steps on a nonempty movie array `M`,
exactly `1` event log remains. -/
private lemma iterate_mergeStep_length_aux {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev) :
    ∀ k (M : MovieArray Ev), M.length = k → 0 < k →
      ((movieArrayMergeStep mergeFn)^[Nat.clog 2 k] M).length = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    intro M hlen hpos
    by_cases h1 : n ≤ 1
    · have hn1 : n = 1 := by omega
      subst hn1
      simpa [Nat.clog_one_right] using hlen
    · have h2 : 2 ≤ n := by omega
      rw [Nat.clog_of_two_le (by omega) h2]
      have hdiv : (n + 2 - 1) / 2 = (n + 1) / 2 := by omega
      rw [hdiv, Function.iterate_succ_apply]
      have hstep_len : (movieArrayMergeStep mergeFn M).length = (n + 1) / 2 := by
        rw [movieArrayMergeStep_length, hlen]
      exact ih ((n + 1) / 2) (by omega) (movieArrayMergeStep mergeFn M) hstep_len (by omega)

/-- Exact bottom-up termination theorem (`main.tex:66`): starting from a nonempty movie array `M`
with `n = M.length` logs, after `⌈log₂ n⌉ = Nat.clog 2 n` merge steps the movie array contains a
single event log covering all points of `M`. -/
public theorem iterate_movieArrayMergeStep_length {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev)
    {M : MovieArray Ev} (hM : M ≠ []) :
    ((movieArrayMergeStep mergeFn)^[Nat.clog 2 M.length] M).length = 1 :=
  iterate_mergeStep_length_aux mergeFn M.length M rfl (List.length_pos_of_ne_nil hM)

/-- Flattened point preservation over any number `r` of bottom-up merge rounds. -/
public theorem iterate_movieArrayMergeStep_points_flatten {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev)
    (hpts : ∀ e₁ e₂, (mergeFn e₁ e₂).points = e₁.points ++ e₂.points)
    (r : ℕ) (M : MovieArray Ev) :
    ((movieArrayMergeStep mergeFn)^[r] M).flatMap MovieEntry.points =
      M.flatMap MovieEntry.points := by
  induction r generalizing M with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih, movieArrayMergeStep_points_flatten mergeFn hpts]

/-! ### 2. Asymptotic `O(n log n)` Work & Parallel Span Analysis (`main.tex:62–66`, `L284`) -/

/-- Total work performed across all pairwise merges in one round of `movieArrayMergeStep`. -/
public def roundWork {Ev : Type*} (cost : MovieEntry Ev → MovieEntry Ev → ℕ) :
    MovieArray Ev → ℕ
  | [] => 0
  | [_] => 0
  | e₁ :: e₂ :: rest => cost e₁ e₂ + roundWork cost rest

/-- Cumulative work across `r` consecutive rounds of `movieArrayMergeStep`. -/
public def totalWork {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev)
    (cost : MovieEntry Ev → MovieEntry Ev → ℕ) : ℕ → MovieArray Ev → ℕ
  | 0, _ => 0
  | r + 1, M => roundWork cost M + totalWork mergeFn cost r (movieArrayMergeStep mergeFn M)

/-- Each merge round performs at most `c * N` total work when pairwise merges run in `O(|L| + |R|)`
time (`main.tex:64`). -/
public theorem roundWork_le_linear {Ev : Type*}
    (cost : MovieEntry Ev → MovieEntry Ev → ℕ) (c : ℕ)
    (hcost : ∀ e₁ e₂, cost e₁ e₂ ≤ c * (e₁.points.length + e₂.points.length)) :
    ∀ M : MovieArray Ev,
      roundWork cost M ≤ c * (M.flatMap MovieEntry.points).length
  | [] => by simp [roundWork]
  | [_] => by simp [roundWork]
  | e₁ :: e₂ :: rest => by
      have ih := roundWork_le_linear cost c hcost rest
      simp only [roundWork, List.flatMap_cons, List.length_append]
      have h1 := hcost e₁ e₂
      calc cost e₁ e₂ + roundWork cost rest
          ≤ c * (e₁.points.length + e₂.points.length) +
              c * (rest.flatMap MovieEntry.points).length := Nat.add_le_add h1 ih
        _ = c * (e₁.points.length + (e₂.points.length +
              (rest.flatMap MovieEntry.points).length)) := by ring

/-- Exact `O(n log n)` total work bound (`main.tex:62–66`): across all `⌈log₂ n⌉` bottom-up
merge rounds starting from `M` with `N` total points, total work is at most
`c * N * ⌈log₂ M.length⌉`. -/
public theorem totalWork_le_mul_clog {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev)
    (cost : MovieEntry Ev → MovieEntry Ev → ℕ) (c : ℕ)
    (hpts : ∀ e₁ e₂, (mergeFn e₁ e₂).points = e₁.points ++ e₂.points)
    (hcost : ∀ e₁ e₂, cost e₁ e₂ ≤ c * (e₁.points.length + e₂.points.length))
    (r : ℕ) (M : MovieArray Ev) :
    totalWork mergeFn cost r M ≤ r * (c * (M.flatMap MovieEntry.points).length) := by
  induction r generalizing M with
  | zero => simp [totalWork]
  | succ k ih =>
      simp only [totalWork]
      have h1 := roundWork_le_linear cost c hcost M
      have h2 := ih (movieArrayMergeStep mergeFn M)
      rw [movieArrayMergeStep_points_flatten mergeFn hpts] at h2
      calc roundWork cost M + totalWork mergeFn cost k (movieArrayMergeStep mergeFn M)
          ≤ c * (M.flatMap MovieEntry.points).length +
              k * (c * (M.flatMap MovieEntry.points).length) := Nat.add_le_add h1 h2
        _ = (k + 1) * (c * (M.flatMap MovieEntry.points).length) := by ring

/-- Cumulative parallel span across the `k` rounds for `n = 2 ^ k` (`main.tex:284`):
if round `r` merges pairs of size `2 ^ r` in time `c * 2 ^ (r + 1)` per concurrent thread, the
sum of per-round parallel times is `2 * c * (2 ^ k - 1)`. -/
public theorem pow_two_parallel_span (c k : ℕ) :
    ∑ r ∈ Finset.range k, c * 2 ^ (r + 1) = 2 * c * (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hge2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      zify [hge, hge2]
      ring

/-! ### 3. GPU Kernel Indexing, Bounds, and Parallel Independence (`main.tex:66`, `L208–230`) -/

/-- Exact midpoint formula for `rightGroupIndex` (`main.tex:219–221`, Figure `kernel_variables`):
whenever `dataOffsetValue` is even (`2 ∣ d`), `rightGroupIndex = g * d + d / 2`. -/
public theorem kernelRightGroupIndex_of_even (g : ℕ) {d : ℕ} (hd : 2 ∣ d) :
    kernelRightGroupIndex g d = g * d + d / 2 := by
  rw [kernelRightGroupIndex_eq]
  rcases hd with ⟨m, rfl⟩
  have hnum : g * (2 * m) + (g + 1) * (2 * m) = 2 * (g * (2 * m) + m) := by ring
  rw [hnum, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

/-- For every thread `g` and positive even `d`, `rightGroupIndex` splits
`[leftGroupIndex, leftGroupIndex + d)` into two equal disjoint halves of size `d / 2`. -/
public theorem kernel_left_right_partition (g : ℕ) {d : ℕ} (hd : 2 ∣ d) (hpos : 0 < d) :
    kernelLeftGroupIndex g d < kernelRightGroupIndex g d ∧
    kernelRightGroupIndex g d < kernelLeftGroupIndex g d + d ∧
    kernelRightGroupIndex g d - kernelLeftGroupIndex g d = d / 2 ∧
    kernelLeftGroupIndex g d + d - kernelRightGroupIndex g d = d / 2 := by
  rw [kernelLeftGroupIndex_eq, kernelRightGroupIndex_of_even g hd]
  rcases hd with ⟨m, rfl⟩
  omega

/-- Point-array index ranges of distinct concurrent GPU threads are pairwise disjoint
(`main.tex:66`, Figure `kernel_variables`). -/
public theorem kernel_point_ranges_disjoint {g₁ g₂ d : ℕ} (hne : g₁ ≠ g₂) :
    Disjoint
      (Set.Ico (kernelLeftGroupIndex g₁ d) (kernelLeftGroupIndex g₁ d + d))
      (Set.Ico (kernelLeftGroupIndex g₂ d) (kernelLeftGroupIndex g₂ d + d)) := by
  rw [Set.disjoint_left]
  intro idx h₁ h₂
  simp only [Set.mem_Ico, kernelLeftGroupIndex_eq] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : g₁ * d + d ≤ g₂ * d := by
      have : (g₁ + 1) * d ≤ g₂ * d := Nat.mul_le_mul_right d hlt
      linarith
    omega
  · have hstep : g₂ * d + d ≤ g₁ * d := by
      have : (g₂ + 1) * d ≤ g₁ * d := Nat.mul_le_mul_right d hgt
      linarith
    omega

/-- Event-list index ranges `[eventListOffset, eventListOffset + 2 * d)` of distinct concurrent
GPU threads are pairwise disjoint (`main.tex:66`, `main.tex:226`). -/
public theorem kernel_eventList_ranges_disjoint {g₁ g₂ d : ℕ} (hne : g₁ ≠ g₂) :
    Disjoint
      (Set.Ico (kernelEventListOffset g₁ d) (kernelEventListOffset g₁ d + 2 * d))
      (Set.Ico (kernelEventListOffset g₂ d) (kernelEventListOffset g₂ d + 2 * d)) := by
  rw [Set.disjoint_left]
  intro idx h₁ h₂
  simp only [Set.mem_Ico, kernelEventListOffset_eq] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : g₁ * d * 2 + 2 * d ≤ g₂ * d * 2 := by
      have : (g₁ + 1) * d ≤ g₂ * d := Nat.mul_le_mul_right d hlt
      linarith
    omega
  · have hstep : g₂ * d * 2 + 2 * d ≤ g₁ * d * 2 := by
      have : (g₂ + 1) * d ≤ g₁ * d := Nat.mul_le_mul_right d hgt
      linarith
    omega

/-- Buffer-safety theorem (`main.tex:109–116`, `main.tex:208–230`): for `n = 2 ^ k`, round `r < k`,
`d = 2 ^ (r + 1)`, and any GPU thread `g < 2 ^ (k - 1 - r)`, both the point-array range and the
event-list range lie strictly within the allocated buffers `P[0..n-1]` and `A, B[0..2*n-1]`. -/
public theorem kernel_ranges_in_bounds {k r g : ℕ} (hr : r < k) (hg : g < 2 ^ (k - 1 - r)) :
    kernelLeftGroupIndex g (2 ^ (r + 1)) + 2 ^ (r + 1) ≤ 2 ^ k ∧
    kernelEventListOffset g (2 ^ (r + 1)) + 2 * 2 ^ (r + 1) ≤ 2 * 2 ^ k := by
  have hprod : 2 ^ (k - 1 - r) * 2 ^ (r + 1) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hg1 : g + 1 ≤ 2 ^ (k - 1 - r) := hg
  have hpt : (g + 1) * 2 ^ (r + 1) ≤ 2 ^ k := by
    calc (g + 1) * 2 ^ (r + 1) ≤ 2 ^ (k - 1 - r) * 2 ^ (r + 1) :=
          Nat.mul_le_mul_right _ hg1
      _ = 2 ^ k := hprod
  rw [kernelLeftGroupIndex_eq, kernelEventListOffset_eq]
  constructor <;> linarith

/-- Sequential application of a list of thread kernels to a global state array. -/
public def runKernelsSeq {Idx Val : Type*} (kernel : ℕ → (Idx → Val) → (Idx → Val))
    (ids : List ℕ) (arr : Idx → Val) : Idx → Val :=
  ids.foldl (fun st g ↦ kernel g st) arr

/-- Disjoint-slice GPU kernels commute pairwise (`main.tex:66`): if each thread `g` reads and
writes only within its assigned slice `slice g` and `slice g₁`, `slice g₂` are disjoint, then
executing `g₁` before `g₂` equals executing `g₂` before `g₁`. -/
public theorem parallel_kernels_commute {Idx Val : Type*}
    (slice : ℕ → Set Idx) (kernel : ℕ → (Idx → Val) → (Idx → Val))
    (hframe : ∀ g arr i, i ∉ slice g → kernel g arr i = arr i)
    (hlocal : ∀ g arr₁ arr₂, (∀ i ∈ slice g, arr₁ i = arr₂ i) →
      ∀ i ∈ slice g, kernel g arr₁ i = kernel g arr₂ i)
    {g₁ g₂ : ℕ} (hdisj : Disjoint (slice g₁) (slice g₂)) (arr : Idx → Val) :
    kernel g₁ (kernel g₂ arr) = kernel g₂ (kernel g₁ arr) := by
  funext i
  by_cases hi1 : i ∈ slice g₁
  · have hi2 : i ∉ slice g₂ := Set.disjoint_left.mp hdisj hi1
    rw [hframe g₂ (kernel g₁ arr) i hi2]
    apply hlocal g₁ (kernel g₂ arr) arr _ i hi1
    intro j hj1
    exact hframe g₂ arr j (Set.disjoint_left.mp hdisj hj1)
  · by_cases hi2 : i ∈ slice g₂
    · rw [hframe g₁ (kernel g₂ arr) i hi1]
      symm
      apply hlocal g₂ (kernel g₁ arr) arr _ i hi2
      intro j hj2
      exact hframe g₁ arr j (Set.disjoint_right.mp hdisj hj2)
    · rw [hframe g₁ _ i hi1, hframe g₂ arr i hi2, hframe g₂ _ i hi2, hframe g₁ arr i hi1]

/-- Simultaneous GPU parallel execution equals sequential execution in any duplicate-free thread
order (`main.tex:66`). -/
public theorem runKernelsSeq_eq_parallel {Idx Val : Type*}
    (slice : ℕ → Set Idx) (kernel : ℕ → (Idx → Val) → (Idx → Val))
    (hframe : ∀ g arr i, i ∉ slice g → kernel g arr i = arr i)
    (hlocal : ∀ g arr₁ arr₂, (∀ i ∈ slice g, arr₁ i = arr₂ i) →
      ∀ i ∈ slice g, kernel g arr₁ i = kernel g arr₂ i)
    (hdisj : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (slice g₁) (slice g₂))
    (ids : List ℕ) (hnodup : ids.Nodup) (arr : Idx → Val) (i : Idx) :
    (∀ g ∈ ids, i ∈ slice g → runKernelsSeq kernel ids arr i = kernel g arr i) ∧
    ((∀ g ∈ ids, i ∉ slice g) → runKernelsSeq kernel ids arr i = arr i) := by
  induction ids generalizing arr with
  | nil =>
      simp [runKernelsSeq]
  | cons g₀ rest ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hg₀NotMem, hnodupRest⟩
      have hStep : runKernelsSeq kernel (g₀ :: rest) arr =
          runKernelsSeq kernel rest (kernel g₀ arr) := rfl
      rw [hStep]
      obtain ⟨hih_mem, hih_out⟩ := ih hnodupRest (kernel g₀ arr)
      constructor
      · intro g hg hig
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hgRest
        · have hout : ∀ g' ∈ rest, i ∉ slice g' := fun g' hg' ↦
            Set.disjoint_left.mp (hdisj g g' (fun h ↦ hg₀NotMem (h ▸ hg'))) hig
          exact hih_out hout
        · rw [hih_mem g hgRest hig]
          apply hlocal g (kernel g₀ arr) arr _ i hig
          intro j hj
          have hne : g₀ ≠ g := fun h ↦ hg₀NotMem (h ▸ hgRest)
          exact hframe g₀ arr j (Set.disjoint_right.mp (hdisj g₀ g hne) hj)
      · intro hall
        rw [hih_out (fun g' hg' ↦ hall g' (List.mem_cons_of_mem g₀ hg'))]
        exact hframe g₀ arr i (hall g₀ (by simp))

/-! ### 4. Figure `main_loop_figure` Off-by-One Counterexample & Repair (`main.tex:188–206`) -/

/-- Concrete counterexample at `n = 4` (the smallest benchmark size in Figure `chart_figure`,
`main.tex:246`): the literal loop `do { ... } while (totalMergesLeft > 1)` of Figure
`main_loop_figure` (`main.tex:190–198`) runs only `1` round (merging pairs with `2` threads) and
exits with `totalMergesLeft = 1`, leaving `2` unmerged sub-hulls instead of `1`. -/
public theorem paperOuterLoop_counterexample_four :
    (paperOuterLoop 4).roundsExecuted = 1 ∧
    (paperOuterLoop 4).totalMergesLeft = 1 ∧
    (paperOuterLoop 4).dataOffsetValue = 4 ∧
    (paperOuterLoop 4).threadSchedule = [2] := by
  rw [paperOuterLoop_eq, paperOuterLoopAux_eq]
  simp

private lemma paperOuterLoopAux_pow_two :
    ∀ m (s : OuterLoopState), s.totalMergesLeft = 2 ^ (m + 1) →
      (paperOuterLoopAux s).roundsExecuted = s.roundsExecuted + m + 1 ∧
      (paperOuterLoopAux s).totalMergesLeft = 1 ∧
      (paperOuterLoopAux s).dataOffsetValue = s.dataOffsetValue * 2 ^ (m + 1) := by
  intro m
  induction m with
  | zero =>
      intro s hs
      rw [paperOuterLoopAux_eq]
      simp [hs]
  | succ j ih =>
      intro s hs
      rw [paperOuterLoopAux_eq]
      have hdiv : (outerLoopBody s).totalMergesLeft = 2 ^ (j + 1) := by
        simp only [outerLoopBody_totalMergesLeft, hs, pow_succ]
        exact Nat.mul_div_cancel _ (by omega)
      have hgt : (outerLoopBody s).totalMergesLeft > 1 := by
        rw [hdiv]
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
        omega
      simp only [hgt, ↓reduceIte]
      obtain ⟨hr, ht, hd⟩ := ih (outerLoopBody s) hdiv
      refine ⟨?_, ht, ?_⟩
      · simp only [outerLoopBody_roundsExecuted] at hr
        omega
      · simp only [outerLoopBody_dataOffsetValue] at hd
        rw [hd, pow_succ, pow_succ]
        ring

/-- General power-of-two counterexample (`main.tex:190–198`, `main.tex:206`): for every
`n = 2 ^ k` with `k ≥ 2`, the literal loop `do { ... } while (totalMergesLeft > 1)` runs only
`k - 1` rounds instead of `k = log₂ n` rounds and exits with `totalMergesLeft = 1`, skipping the
final 1-thread merge of the two halves. -/
public theorem paperOuterLoop_pow_two_short {k : ℕ} (hk : 2 ≤ k) :
    (paperOuterLoop (2 ^ k)).roundsExecuted = k - 1 ∧
    (paperOuterLoop (2 ^ k)).totalMergesLeft = 1 ∧
    (paperOuterLoop (2 ^ k)).dataOffsetValue = 2 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [paperOuterLoop_eq]
  have hinit : (initOuterLoopState (2 ^ (m + 2))).totalMergesLeft = 2 ^ (m + 1) := by
    simp only [initOuterLoopState_totalMergesLeft, pow_succ]
    exact Nat.mul_div_cancel _ (by omega)
  obtain ⟨hr, ht, hd⟩ := paperOuterLoopAux_pow_two m (initOuterLoopState (2 ^ (m + 2))) hinit
  refine ⟨?_, ht, ?_⟩
  · simp only [initOuterLoopState_roundsExecuted, zero_add] at hr
    omega
  · simp only [initOuterLoopState_dataOffsetValue] at hd
    rw [hd, pow_succ]
    ring

/-- At `n = 2`, the `do ... while` loop runs once (`totalMergesLeft` drops from `1` to `0`) and
happens to complete the single required merge. -/
public theorem paperOuterLoop_two_succeeds :
    (paperOuterLoop 2).roundsExecuted = 1 ∧
    (paperOuterLoop 2).totalMergesLeft = 0 ∧
    (paperOuterLoop 2).threadSchedule = [1] := by
  rw [paperOuterLoop_eq, paperOuterLoopAux_eq]
  simp

private lemma repairedOuterLoopAux_pow_two :
    ∀ m (s : OuterLoopState), s.totalMergesLeft = 2 ^ m →
      (repairedOuterLoopAux s).roundsExecuted = s.roundsExecuted + m + 1 ∧
      (repairedOuterLoopAux s).totalMergesLeft = 0 ∧
      (repairedOuterLoopAux s).dataOffsetValue = s.dataOffsetValue * 2 ^ (m + 1) ∧
      (repairedOuterLoopAux s).buffersSwapped = xor s.buffersSwapped ((m + 1) % 2 == 1) ∧
      (repairedOuterLoopAux s).threadSchedule =
        s.threadSchedule ++ (List.range (m + 1)).map (fun r ↦ 2 ^ (m - r)) := by
  intro m
  induction m with
  | zero =>
      intro s hs
      rw [repairedOuterLoopAux_eq]
      have hge1 : s.totalMergesLeft ≥ 1 := by omega
      simp only [hge1, ↓reduceIte]
      rw [repairedOuterLoopAux_eq]
      have h0 : (outerLoopBody s).totalMergesLeft = 0 := by simp [hs]
      have hnot : ¬ (outerLoopBody s).totalMergesLeft ≥ 1 := by omega
      simp only [hnot, ↓reduceIte]
      refine ⟨by simp, h0, by simp, ?_, by simp [hs]⟩
      simp only [outerLoopBody_buffersSwapped]
      cases s.buffersSwapped <;> rfl
  | succ j ih =>
      intro s hs
      rw [repairedOuterLoopAux_eq]
      have hge1 : s.totalMergesLeft ≥ 1 := by
        rw [hs]; exact Nat.one_le_two_pow
      simp only [hge1, ↓reduceIte]
      have hdiv : (outerLoopBody s).totalMergesLeft = 2 ^ j := by
        simp only [outerLoopBody_totalMergesLeft, hs, pow_succ]
        exact Nat.mul_div_cancel _ (by omega)
      obtain ⟨hr, ht, hd, hbuf, hsched⟩ := ih (outerLoopBody s) hdiv
      refine ⟨?_, ht, ?_, ?_, ?_⟩
      · simp only [outerLoopBody_roundsExecuted] at hr; omega
      · simp only [outerLoopBody_dataOffsetValue] at hd
        rw [hd, pow_succ, pow_succ]; ring
      · simp only [outerLoopBody_buffersSwapped] at hbuf
        rw [hbuf]
        have hpar : ((j + 1 + 1) % 2 == 1) = !((j + 1) % 2 == 1) := by
          rcases Nat.mod_two_eq_zero_or_one (j + 1) with h0 | h1
          · have h2 : (j + 1 + 1) % 2 = 1 := by omega
            simp [h0, h2]
          · have h2 : (j + 1 + 1) % 2 = 0 := by omega
            simp [h1, h2]
        rw [hpar]
        cases s.buffersSwapped <;> cases ((j + 1) % 2 == 1) <;> rfl
      · simp only [outerLoopBody_threadSchedule, hs] at hsched
        rw [hsched, List.append_assoc]
        congr 1
        symm
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.sub_zero, List.singleton_append]
        congr 1
        apply List.map_congr_left
        intro r _
        simp [Function.comp]

/-- Repaired outer loop theorem (`main.tex:190–206`): replacing `while (totalMergesLeft > 1)` with
`while (totalMergesLeft ≥ 1)` executes all `k = log₂ n` rounds for every power of two `n = 2 ^ k`
(`k ≥ 1`), launching threads `[2^(k-1), 2^(k-2), ..., 2, 1]`, terminating with
`totalMergesLeft = 0`, `dataOffsetValue = 2^(k+1)`, and buffer-swap parity `k % 2 == 1`. -/
public theorem repairedOuterLoop_pow_two_complete {k : ℕ} (hk : 1 ≤ k) :
    (repairedOuterLoop (2 ^ k)).roundsExecuted = k ∧
    (repairedOuterLoop (2 ^ k)).totalMergesLeft = 0 ∧
    (repairedOuterLoop (2 ^ k)).dataOffsetValue = 2 ^ (k + 1) ∧
    (repairedOuterLoop (2 ^ k)).buffersSwapped = (k % 2 == 1) ∧
    (repairedOuterLoop (2 ^ k)).threadSchedule =
      (List.range k).map (fun r ↦ 2 ^ (k - 1 - r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [repairedOuterLoop_eq]
  have hinit : (initOuterLoopState (2 ^ (m + 1))).totalMergesLeft = 2 ^ m := by
    simp only [initOuterLoopState_totalMergesLeft, pow_succ]
    exact Nat.mul_div_cancel _ (by omega)
  obtain ⟨hr, ht, hd, hbuf, hsched⟩ :=
    repairedOuterLoopAux_pow_two m (initOuterLoopState (2 ^ (m + 1))) hinit
  refine ⟨?_, ht, ?_, ?_, ?_⟩
  · simp only [initOuterLoopState_roundsExecuted, zero_add] at hr; exact hr
  · simp only [initOuterLoopState_dataOffsetValue] at hd
    rw [hd, pow_succ]; ring
  · simp only [initOuterLoopState_buffersSwapped, Bool.false_xor] at hbuf; exact hbuf
  · simp only [initOuterLoopState_threadSchedule, List.nil_append] at hsched
    rw [hsched]
    apply List.map_congr_left
    intro r _
    simp

end Papers.arxiv_1205_1171

end
