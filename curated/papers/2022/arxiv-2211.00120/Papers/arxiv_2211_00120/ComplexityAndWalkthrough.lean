module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Wald, "GPU-friendly, Parallel, and
   (Almost-)In-Place Construction of Left-Balanced k-d Trees", arXiv:2211.00120,
   https://arxiv.org/abs/2211.00120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2211_00120.WidestDimension
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Bounds and Section 5 Algorithm Walkthrough

This module formalizes the complexity guarantees (Abstract, Sections 6–8) and the complete
step-by-step 10-point walkthrough (Section 5, `main.tex:581-715`) of Ingo Wald,
*"GPU-friendly, Parallel, and (Almost-)In-Place Construction of Left-Balanced k-d Trees"*
(`arXiv:2211.00120`, Revision 3 / v4):

- **Time-tracked `TimeM` builders** (`parallelKDTreeBuildTimeM`,
  `parallelKDTreeBuildWidestTimeM`) directly built on top of `Cslib.Algorithms.Lean.TimeM` and
  `Cslib.Algorithms.Lean.TimeM.mergeSort` (reusing `Cslib.Algorithms.Lean.TimeM.mergeSort_correct`
  and `Cslib.Algorithms.Lean.TimeM.mergeSort_time`).
- **Exact serial & asymptotic $O(N \log^2 N)$ complexity bounds** (`roundRobinWorkBound_isBigO`,
  `widestDimWorkBound_isBigO`), **temporary storage bound** (exactly `N` integer tags,
  `tagStorage_eq_length`), **iteration count** (`numLevels N ≤ Nat.log 2 N + 1`), and
  **$K$-processor parallel step bound** (`parallel_step_bound`).
- **Exact Section 5 walkthrough verification** (`walkthrough_step0_sort` through
  `walkthrough_final_build`), verifying every intermediate tag and point array listed in
  `main.tex:635-711`, plus non-degenerate intended-domain witnesses for both round-robin and
  split-widest-dimension left-balanced k-d trees.
-/

public section

namespace Papers.arxiv_2211_00120

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### `TimeM`-Instrumented Construction via `Cslib` MergeSort (Sections 6–8) -/

/-- Tagged `k`-dimensional point wrapper endowed with a total `LinearOrder` refining `kdLE dim`,
so `Cslib.Algorithms.Lean.TimeM.mergeSort` applies directly. -/
@[ext]
structure TaggedEntry (α : Type) (k : ℕ) (dim : ℕ → Fin k) where
  /-- Current sub-tree tag of the data point. -/
  tag : ℕ
  /-- `k`-dimensional coordinates of the data point. -/
  pt : Fin k → α

/-- Injective lexicographic key `(tag, pt (dim tag), List.ofFn pt)` for `TaggedEntry`. -/
@[expose]
def TaggedEntry.key {α : Type} {k : ℕ} {dim : ℕ → Fin k}
    (e : TaggedEntry α k dim) : ℕ ×ₗ (α ×ₗ List α) :=
  toLex (e.tag, toLex (e.pt (dim e.tag), List.ofFn e.pt))

/-- `TaggedEntry.key` is injective. -/
theorem TaggedEntry.key_injective {α : Type} {k : ℕ} {dim : ℕ → Fin k} :
    Function.Injective (@TaggedEntry.key α k dim) := by
  intro a b h
  have h1 : a.tag = b.tag := congrArg (fun x ↦ (ofLex x).1) h
  have h2 : List.ofFn a.pt = List.ofFn b.pt :=
    congrArg (fun x ↦ (ofLex (ofLex x).2).2) h
  exact TaggedEntry.ext h1 (List.ofFn_injective h2)

/-- Canonical `LinearOrder` on `TaggedEntry α k dim` pulled back from the lexicographic order. -/
instance instLinearOrderTaggedEntry {α : Type} [LinearOrder α] {k : ℕ} {dim : ℕ → Fin k} :
    LinearOrder (TaggedEntry α k dim) :=
  LinearOrder.lift' TaggedEntry.key TaggedEntry.key_injective

/-- The `LinearOrder` on `TaggedEntry` refines the paper's nested sort preorder `kdLE dim`. -/
theorem TaggedEntry.le_implies_kdLE {α : Type} [LinearOrder α] {k : ℕ} {dim : ℕ → Fin k}
    {a b : TaggedEntry α k dim} (hle : a ≤ b) :
    kdLE dim (a.tag, a.pt) (b.tag, b.pt) := by
  have hk : a.key ≤ b.key := hle
  rw [TaggedEntry.key, TaggedEntry.key, Prod.Lex.toLex_le_toLex] at hk
  rw [kdLE_iff]
  rcases hk with hlt | ⟨heq, hrest⟩
  · exact Or.inl hlt
  · rw [Prod.Lex.toLex_le_toLex] at hrest
    rcases hrest with hclt | ⟨hceq, _⟩
    · exact Or.inr ⟨heq, le_of_lt hclt⟩
    · exact Or.inr ⟨heq, le_of_eq hceq⟩

/-- Time-instrumented sort of tagged points using `Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
def sortTaggedTimeM {α : Type} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) : TimeM ℕ (List (ℕ × (Fin k → α))) := do
  let sorted ← Cslib.Algorithms.Lean.TimeM.mergeSort
    (pairs.map (fun p ↦ (⟨p.1, p.2⟩ : TaggedEntry α k dim)))
  return sorted.map (fun e ↦ (e.tag, e.pt))

/-- `sortTaggedTimeM` returns a permutation of its input. -/
theorem sortTaggedTimeM_perm {α : Type} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) :
    List.Perm (sortTaggedTimeM dim pairs).ret pairs := by
  simp only [sortTaggedTimeM, TimeM.ret_bind, TimeM.ret_pure]
  have hp := (Cslib.Algorithms.Lean.TimeM.mergeSort_perm
    (pairs.map (fun p ↦ (⟨p.1, p.2⟩ : TaggedEntry α k dim)))).map (fun e ↦ (e.tag, e.pt))
  simpa [List.map_map, Function.comp_def] using hp

/-- `sortTaggedTimeM` returns a list sorted by `kdLE dim`. -/
theorem sortTaggedTimeM_pairwise {α : Type} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) :
    (sortTaggedTimeM dim pairs).ret.Pairwise (kdLE dim) := by
  simp only [sortTaggedTimeM, TimeM.ret_bind, TimeM.ret_pure]
  rw [List.pairwise_map]
  exact (Cslib.Algorithms.Lean.TimeM.mergeSort_sorted _).imp
    (fun {_ _} hle ↦ TaggedEntry.le_implies_kdLE hle)

/-- Exact comparison-count bound for `sortTaggedTimeM`: at most `N * ⌈log₂ N⌉`
(from `Cslib.Algorithms.Lean.TimeM.mergeSort_time`). -/
theorem sortTaggedTimeM_time_le {α : Type} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) :
    (sortTaggedTimeM dim pairs).time ≤ pairs.length * Nat.clog 2 pairs.length := by
  simp only [sortTaggedTimeM, TimeM.time_bind, TimeM.time_pure, add_zero]
  have ht := Cslib.Algorithms.Lean.TimeM.mergeSort_time
    (pairs.map (fun p ↦ (⟨p.1, p.2⟩ : TaggedEntry α k dim)))
  simpa [List.length_map] using ht

/-- Time-instrumented round-robin tag update charging `O(1)` (1 tick) per data point. -/
def updateTagsTimeM {β : Type} (l : ℕ) (pairs : List (ℕ × β)) : TimeM ℕ (List (ℕ × β)) := do
  TimeM.tick pairs.length
  return updateTags l pairs

/-- Time-instrumented round-robin iteration (sort + `O(1)`-per-node tag update). -/
def parallelKDTreeStepTimeM {α : Type} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (l : ℕ) (pairs : List (ℕ × (Fin k → α))) : TimeM ℕ (List (ℕ × (Fin k → α))) := do
  let sorted ← sortTaggedTimeM dim pairs
  updateTagsTimeM l sorted

/-- Run `steps` time-instrumented round-robin iterations. -/
def runParallelStepsTimeM {α : Type} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) : ℕ → TimeM ℕ (List (ℕ × (Fin k → α)))
  | 0 => pure pairs
  | l + 1 => do
    let prev ← runParallelStepsTimeM dim pairs l
    parallelKDTreeStepTimeM dim l prev

/-- Full time-instrumented round-robin parallel k-d tree builder (`TimeM ℕ`). -/
def parallelKDTreeBuildTimeM {α : Type} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) : TimeM ℕ (List (Fin k → α)) := do
  let final ← runParallelStepsTimeM (roundRobinDim hk) (pts.map (0, ·)) (numLevels pts.length)
  return final.map Prod.snd

/-- Time-instrumented widest-dimension tag update charging `O(log N)` (`numLevels N` ticks)
per data point for the bottom-up ancestor walk (Section 6, `main.tex:781-784`). -/
def updateTagsWidestTimeM {α : Type} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (l : ℕ)
    (pairs : List (ℕ × (Fin k → α))) : TimeM ℕ (List (ℕ × (Fin k → α))) := do
  TimeM.tick (pairs.length * numLevels pairs.length)
  return updateTagsWidest hk B₀ p₀ l pairs

/-- Run `steps` time-instrumented widest-dimension iterations. -/
def runParallelStepsWidestTimeM {α : Type} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α)
    (pairs : List (ℕ × (Fin k → α))) : ℕ → TimeM ℕ (List (ℕ × (Fin k → α)))
  | 0 => pure pairs
  | l + 1 => do
    let prev ← runParallelStepsWidestTimeM hk B₀ p₀ pairs l
    let sorted ← sortTaggedTimeM (unpackDim hk) prev
    updateTagsWidestTimeM hk B₀ p₀ l sorted

/-- Full time-instrumented split-widest-dimension k-d tree builder (`TimeM ℕ`). -/
def parallelKDTreeBuildWidestTimeM {α : Type} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) : List (Fin k → α) → TimeM ℕ (List (Fin k → α))
  | [] => pure []
  | p₀ :: ps => do
    let B₀ := sceneBox p₀ ps
    let init := (p₀ :: ps).map (packTag k 0 (widestDim hk B₀), ·)
    let final ← runParallelStepsWidestTimeM hk B₀ p₀ init (numLevels (p₀ :: ps).length)
    return final.map Prod.snd

/-- Functional correctness of the `TimeM`-instrumented round-robin builder
(via `parallelKDTreeBuild_generic_correct`). -/
theorem parallelKDTreeBuildTimeM_correct {α : Type} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) :
    List.Perm (parallelKDTreeBuildTimeM hk pts).ret pts ∧
    IsRoundRobinKDTree hk (parallelKDTreeBuildTimeM hk pts).ret := by
  let dim := roundRobinDim hk
  let sortStep : ℕ → List (ℕ × (Fin k → α)) → List (ℕ × (Fin k → α)) :=
    fun _ xs ↦ (sortTaggedTimeM dim xs).ret
  have hret : ∀ m,
      (runParallelStepsTimeM dim (pts.map (0, ·)) m).ret =
        Nat.rec (pts.map (0, ·)) (fun l prev ↦ updateTags l (sortStep l prev)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [runParallelStepsTimeM, parallelKDTreeStepTimeM, updateTagsTimeM,
        TimeM.ret_bind, TimeM.ret_pure, ih]
      rfl
  have hgen := parallelKDTreeBuild_generic_correct dim sortStep
    (fun _ xs ↦ sortTaggedTimeM_perm dim xs)
    (fun _ xs ↦ sortTaggedTimeM_pairwise dim xs) pts
  simp only [parallelKDTreeBuildTimeM, TimeM.ret_bind, TimeM.ret_pure]
  rw [show (runParallelStepsTimeM (roundRobinDim hk) (pts.map (0, ·)) (numLevels pts.length)).ret =
      Nat.rec (pts.map (0, ·)) (fun l prev ↦ updateTags l (sortStep l prev))
        (numLevels pts.length) from hret (numLevels pts.length)]
  exact ⟨hgen.1, (isRoundRobinKDTree_iff hk _).mpr hgen.2⟩

/-- Explicit serial work bound `L * (N * ⌈log₂ N⌉ + N)` for the round-robin builder. -/
@[expose]
def roundRobinWorkBound (N : ℕ) : ℕ :=
  numLevels N * (N * Nat.clog 2 N + N)

/-- Explicit serial work bound `L * (N * ⌈log₂ N⌉ + N * L)` for the widest-dimension builder. -/
@[expose]
def widestDimWorkBound (N : ℕ) : ℕ :=
  numLevels N * (N * Nat.clog 2 N + N * numLevels N)

/-- Exact serial time bound for `parallelKDTreeBuildTimeM`:
at most `numLevels N * (N * ⌈log₂ N⌉ + N)` total comparisons and tag updates. -/
theorem parallelKDTreeBuildTimeM_time_le {α : Type} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) :
    (parallelKDTreeBuildTimeM hk pts).time ≤ roundRobinWorkBound pts.length := by
  have hrun : ∀ m,
      (runParallelStepsTimeM (roundRobinDim hk) (pts.map (0, ·)) m).ret.length = pts.length ∧
      (runParallelStepsTimeM (roundRobinDim hk) (pts.map (0, ·)) m).time ≤
        m * (pts.length * Nat.clog 2 pts.length + pts.length) := by
    intro m
    induction m with
    | zero => simp [runParallelStepsTimeM]
    | succ m ih =>
      rcases ih with ⟨hlen, htime⟩
      have hperm_len :
          (sortTaggedTimeM (roundRobinDim hk)
            (runParallelStepsTimeM (roundRobinDim hk) (pts.map (0, ·)) m).ret).ret.length =
            pts.length := by
        rw [(sortTaggedTimeM_perm _ _).length_eq, hlen]
      have hsort_t := sortTaggedTimeM_time_le (roundRobinDim hk)
        (runParallelStepsTimeM (roundRobinDim hk) (pts.map (0, ·)) m).ret
      rw [hlen] at hsort_t
      refine ⟨?_, ?_⟩
      · simp only [runParallelStepsTimeM, parallelKDTreeStepTimeM, updateTagsTimeM,
          TimeM.ret_bind, TimeM.ret_pure, length_updateTags, hperm_len]
      · simp only [runParallelStepsTimeM, parallelKDTreeStepTimeM, updateTagsTimeM,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, hperm_len]
        rw [Nat.succ_mul]
        omega
  simp only [parallelKDTreeBuildTimeM, TimeM.time_bind, TimeM.time_pure, add_zero,
    roundRobinWorkBound]
  exact (hrun (numLevels pts.length)).2

/-- Exact serial time bound for `parallelKDTreeBuildWidestTimeM`:
at most `numLevels N * (N * ⌈log₂ N⌉ + N * numLevels N)` (Section 6, `main.tex:781-787`). -/
theorem parallelKDTreeBuildWidestTimeM_time_le {α : Type} [AddCommGroup α] [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (pts : List (Fin k → α)) :
    (parallelKDTreeBuildWidestTimeM hk pts).time ≤ widestDimWorkBound pts.length := by
  cases pts with
  | nil => simp [parallelKDTreeBuildWidestTimeM, widestDimWorkBound]
  | cons p₀ ps =>
    let B₀ := sceneBox p₀ ps
    let init := (p₀ :: ps).map (packTag k 0 (widestDim hk B₀), ·)
    have hrun : ∀ m,
        (runParallelStepsWidestTimeM hk B₀ p₀ init m).ret.length = (p₀ :: ps).length ∧
        (runParallelStepsWidestTimeM hk B₀ p₀ init m).time ≤
          m * ((p₀ :: ps).length * Nat.clog 2 (p₀ :: ps).length +
            (p₀ :: ps).length * numLevels (p₀ :: ps).length) := by
      intro m
      induction m with
      | zero => simp [runParallelStepsWidestTimeM, init]
      | succ m ih =>
        rcases ih with ⟨hlen, htime⟩
        have hperm_len :
            (sortTaggedTimeM (unpackDim hk)
              (runParallelStepsWidestTimeM hk B₀ p₀ init m).ret).ret.length =
              (p₀ :: ps).length := by
          rw [(sortTaggedTimeM_perm _ _).length_eq, hlen]
        have hsort_t := sortTaggedTimeM_time_le (unpackDim hk)
          (runParallelStepsWidestTimeM hk B₀ p₀ init m).ret
        rw [hlen] at hsort_t
        refine ⟨?_, ?_⟩
        · simp only [runParallelStepsWidestTimeM, updateTagsWidestTimeM,
            TimeM.ret_bind, TimeM.ret_pure, length_updateTagsWidest, hperm_len]
        · simp only [runParallelStepsWidestTimeM, updateTagsWidestTimeM,
            TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, hperm_len]
          rw [Nat.succ_mul]
          omega
    simp only [parallelKDTreeBuildWidestTimeM, TimeM.time_bind, TimeM.time_pure, add_zero,
      widestDimWorkBound]
    exact (hrun (numLevels (p₀ :: ps).length)).2

/-! ### Asymptotic $O(N \log^2 N)$, Temporary Storage, and $K$-Processor Bounds -/

private theorem numLevels_le_real_log {N : ℕ} (hN : 2 ≤ N) :
    (numLevels N : ℝ) ≤ (2 / Real.log 2 + 1) * Real.log (N : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnatlog : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hlog_pow : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlog_pow
  rw [numLevels_eq_log_succ (by omega)]
  push_cast
  have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogN_ge
  have h2 : (Nat.log 2 N : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
    linarith [show (2 / Real.log 2) * Real.log (N : ℝ) =
      Real.log (N : ℝ) / Real.log 2 + Real.log (N : ℝ) / Real.log 2 by ring]
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := le_trans (le_of_lt hlog2_pos) hlogN_ge
  linarith

private theorem clog_two_le_numLevels (N : ℕ) : Nat.clog 2 N ≤ numLevels N := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [numLevels_eq_log_succ (Nat.pos_of_ne_zero hN)]
    exact Nat.clog_le_iff_le_pow (by norm_num) |>.mpr
      (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) N))

/-- **Asymptotic Complexity Bound (Sections 6, 7, 8 — `main.tex:786-787, 801, 903`)**:
the widest-dimension serial work bound `L * (N * ⌈log₂ N⌉ + N * L)` is `O(N log² N)`. -/
theorem widestDimWorkBound_isBigO :
    (fun N : ℕ ↦ (widestDimWorkBound N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  let C : ℝ := 2 * (2 / Real.log 2 + 1) ^ 2
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
  have hL := numLevels_le_real_log hN
  have hclog : (Nat.clog 2 N : ℝ) ≤ (numLevels N : ℝ) := by
    exact_mod_cast clog_two_le_numLevels N
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hlogN_nonneg : (0 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hwb_nonneg : (0 : ℝ) ≤ (widestDimWorkBound N : ℝ) := by positivity
  rw [Real.norm_of_nonneg hwb_nonneg, Real.norm_of_nonneg (by positivity)]
  have hL_nonneg : (0 : ℝ) ≤ (numLevels N : ℝ) := by positivity
  have hstep1 : (widestDimWorkBound N : ℝ) ≤ 2 * (N : ℝ) * (numLevels N : ℝ) ^ 2 := by
    simp only [widestDimWorkBound]
    push_cast
    have hmul : (N : ℝ) * (Nat.clog 2 N : ℝ) ≤ (N : ℝ) * (numLevels N : ℝ) :=
      mul_le_mul_of_nonneg_left hclog hN_nonneg
    nlinarith
  have hsq : (numLevels N : ℝ) ^ 2 ≤ ((2 / Real.log 2 + 1) * Real.log (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hL_nonneg hL 2
  calc (widestDimWorkBound N : ℝ)
      ≤ 2 * (N : ℝ) * (numLevels N : ℝ) ^ 2 := hstep1
    _ ≤ 2 * (N : ℝ) * ((2 / Real.log 2 + 1) * Real.log (N : ℝ)) ^ 2 := by nlinarith
    _ = C * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by dsimp only [C]; ring

/-- **Asymptotic Complexity Bound (Round-Robin, Sections 7–8 — `main.tex:801, 903`)**:
the round-robin serial work bound `L * (N * ⌈log₂ N⌉ + N)` is `O(N log² N)`. -/
theorem roundRobinWorkBound_isBigO :
    (fun N : ℕ ↦ (roundRobinWorkBound N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  refine Asymptotics.IsBigO.trans ?_ widestDimWorkBound_isBigO
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hL : 1 ≤ numLevels N := numLevels_pos (by omega)
  have hle : roundRobinWorkBound N ≤ widestDimWorkBound N := by
    simp only [roundRobinWorkBound, widestDimWorkBound]
    have h1 : N ≤ N * numLevels N := Nat.le_mul_of_pos_right N hL
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
  exact_mod_cast hle

/-- **Temporary Storage Bound (Abstract L75, Section 7 L802–805)**:
at every iteration `m`, the working tag-and-point array has length exactly `N`, requiring
exactly one integer tag per data point independent of the point dimension `k`. -/
theorem tagStorage_eq_length {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pts : List (Fin k → α)) (m : ℕ) :
    (runParallelSteps dim (pts.map (0, ·)) m).length = pts.length := by
  induction m with
  | zero => rw [runParallelSteps_zero, List.length_map]
  | succ m ih =>
    rw [runParallelSteps_succ, length_updateTags, (sortTagged_perm dim _).length_eq, ih]

/-- **Parallel Step Bound on `K` Processors (Section 8, `main.tex:903-904`)**:
if each parallel sort on `K ≥ 1` processors takes at most `C * ⌈N / K⌉ * numLevels N` parallel
steps, then `numLevels N` iterations of sort plus parallel tag update (`⌈N / K⌉` steps for
round-robin, `⌈N / K⌉ * numLevels N` steps for widest-dimension) complete in at most
`(C + 1) * ⌈N / K⌉ * (numLevels N) ^ 2` parallel steps. -/
theorem parallel_step_bound (N K C Tsort : ℕ)
    (hsort : Tsort ≤ C * ((N + K - 1) / K) * numLevels N) :
    numLevels N * (Tsort + ((N + K - 1) / K) * numLevels N) ≤
      (C + 1) * ((N + K - 1) / K) * (numLevels N) ^ 2 := by
  have h1 : Tsort + ((N + K - 1) / K) * numLevels N ≤
      (C + 1) * ((N + K - 1) / K) * numLevels N := by
    have hring : (C + 1) * ((N + K - 1) / K) * numLevels N =
        C * ((N + K - 1) / K) * numLevels N + ((N + K - 1) / K) * numLevels N := by ring
    omega
  calc numLevels N * (Tsort + ((N + K - 1) / K) * numLevels N)
      ≤ numLevels N * ((C + 1) * ((N + K - 1) / K) * numLevels N) :=
        Nat.mul_le_mul_left _ h1
    _ = (C + 1) * ((N + K - 1) / K) * (numLevels N) ^ 2 := by ring

/-! ### Strict-Order Sort Uniqueness and Section 5 Walkthrough (`main.tex:581-715`) -/

private theorem perm_eq_of_pairwise_kdLE_kdLT {α : Type*} [LinearOrder α] {k : ℕ}
    (dim : ℕ → Fin k) :
    ∀ {xs target : List (ℕ × (Fin k → α))},
      List.Perm xs target →
      xs.Pairwise (kdLE dim) →
      target.Pairwise (kdLT dim) →
      xs = target
  | xs, [], hperm, _, _ => (List.Perm.nil_eq hperm.symm).symm
  | [], _ :: _, hperm, _, _ => absurd hperm.length_eq (by simp)
  | x :: xs, a :: tl, hperm, hxs_ord, ht_ord => by
    have ⟨ha_lt, htl_ord⟩ := List.pairwise_cons.mp ht_ord
    have ⟨hx_le, hxs_ord'⟩ := List.pairwise_cons.mp hxs_ord
    have hxa : x = a := by
      have hx_mem : x ∈ a :: tl := hperm.mem_iff.mp (by simp)
      rw [List.mem_cons] at hx_mem
      rcases hx_mem with rfl | hx_tl
      · rfl
      · exfalso
        have ha_mem : a ∈ x :: xs := hperm.symm.mem_iff.mp (by simp)
        rw [List.mem_cons] at ha_mem
        rcases ha_mem with rfl | ha_xs
        · have hself := (kdLT_iff dim a a).mp (ha_lt a hx_tl)
          rcases hself with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
        · have hle := hx_le a ha_xs
          have hlt := ha_lt x hx_tl
          exact ((kdLE_iff_not_kdLT dim x a).mp hle) hlt
    subst hxa
    have hperm' : List.Perm xs tl := hperm.cons_inv
    rw [perm_eq_of_pairwise_kdLE_kdLT dim hperm' hxs_ord' htl_ord]

/-- If `target` is a permutation of `pairs` that is strictly increasing under `kdLT dim`,
then `sortTagged dim pairs = target`. -/
theorem sortTagged_eq_of_pairwise_kdLT {α : Type*} [LinearOrder α] {k : ℕ}
    (dim : ℕ → Fin k) {pairs target : List (ℕ × (Fin k → α))}
    (hperm : List.Perm pairs target)
    (hstrict : target.Pairwise (kdLT dim)) :
    sortTagged dim pairs = target :=
  perm_eq_of_pairwise_kdLE_kdLT dim ((sortTagged_perm dim pairs).trans hperm)
    (sortTagged_pairwise dim pairs) hstrict

/-- Helper constructor for 2D integer points `int2` used in Section 5. -/
@[expose]
def pt2 (x y : ℤ) : Fin 2 → ℤ := fun i ↦ if i.val = 0 then x else y

/-- The 10 2D data points from the Section 5 walkthrough (`main.tex:631`):
`((10,15),(46,63),(68,21),(40,33),(25,54),(15,43),(44,58),(45,40),(62,69),(53,67))`. -/
@[expose]
def walkthroughPts : List (Fin 2 → ℤ) :=
  [pt2 10 15, pt2 46 63, pt2 68 21, pt2 40 33, pt2 25 54,
   pt2 15 43, pt2 44 58, pt2 45 40, pt2 62 69, pt2 53 67]

/-- Expected final left-balanced k-d tree array from Section 5 (`main.tex:706-711`). -/
@[expose]
def walkthroughExpectedFinal : List (Fin 2 → ℤ) :=
  [pt2 46 63, pt2 15 43, pt2 53 67, pt2 40 33, pt2 44 58,
   pt2 68 21, pt2 62 69, pt2 10 15, pt2 45 40, pt2 25 54]

private theorem nat_log_two_of_bounds {n k : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    Nat.log 2 n = k :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2))
    (Nat.le_log_of_pow_le (by norm_num) h1)

private theorem walkthrough_numLevels : numLevels 10 = 4 := by
  rw [numLevels_eq_log_succ (by omega), nat_log_two_of_bounds (k := 3) (by norm_num) (by norm_num)]

private theorem walkthrough_levels :
    level 0 = 0 ∧ level 1 = 1 ∧ level 2 = 1 ∧ level 3 = 2 ∧ level 4 = 2 ∧
    level 5 = 2 ∧ level 6 = 2 ∧ level 7 = 3 ∧ level 8 = 3 ∧ level 9 = 3 ∧
    level 11 = 3 ∧ level 13 = 3 := by
  refine ⟨level_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact nat_log_two_of_bounds (by norm_num) (by norm_num)

private theorem walkthrough_fullTreeSizes :
    fullTreeSize 0 = 0 ∧ fullTreeSize 1 = 1 ∧ fullTreeSize 2 = 3 := by
  refine ⟨fullTreeSize_zero, fullTreeSize_one, ?_⟩
  rw [fullTreeSize_succ, fullTreeSize_one]

private theorem walkthrough_subtreeSizes :
    subtreeSize 10 1 = 6 ∧ subtreeSize 10 3 = 3 ∧ subtreeSize 10 4 = 2 ∧
    subtreeSize 10 5 = 1 ∧ subtreeSize 10 6 = 1 ∧ subtreeSize 10 7 = 1 ∧
    subtreeSize 10 8 = 1 ∧ subtreeSize 10 9 = 1 ∧ subtreeSize 10 11 = 0 ∧
    subtreeSize 10 13 = 0 := by
  have h11 : subtreeSize 10 11 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h12 : subtreeSize 10 12 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h13 : subtreeSize 10 13 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h14 : subtreeSize 10 14 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h15 : subtreeSize 10 15 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h16 : subtreeSize 10 16 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h17 : subtreeSize 10 17 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h18 : subtreeSize 10 18 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h19 : subtreeSize 10 19 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h20 : subtreeSize 10 20 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h10 : subtreeSize 10 10 = 0 := subtreeSize_eq_zero_of_le (by omega)
  have h7 : subtreeSize 10 7 = 1 := by
    rw [subtreeSize_eq_one_add_children (by omega), show lChild 7 = 15 from rfl,
      show rChild 7 = 16 from rfl, h15, h16]
  have h8 : subtreeSize 10 8 = 1 := by
    rw [subtreeSize_eq_one_add_children (by omega), show lChild 8 = 17 from rfl,
      show rChild 8 = 18 from rfl, h17, h18]
  have h9 : subtreeSize 10 9 = 1 := by
    rw [subtreeSize_eq_one_add_children (by omega), show lChild 9 = 19 from rfl,
      show rChild 9 = 20 from rfl, h19, h20]
  have h5 : subtreeSize 10 5 = 1 := by
    rw [subtreeSize_eq_one_add_children (by omega), show lChild 5 = 11 from rfl,
      show rChild 5 = 12 from rfl, h11, h12]
  have h6 : subtreeSize 10 6 = 1 := by
    rw [subtreeSize_eq_one_add_children (by omega), show lChild 6 = 13 from rfl,
      show rChild 6 = 14 from rfl, h13, h14]
  have h4 : subtreeSize 10 4 = 2 := by
    rw [subtreeSize_eq_one_add_children (by omega), show lChild 4 = 9 from rfl,
      show rChild 4 = 10 from rfl, h9, h10]
  have h3 : subtreeSize 10 3 = 3 := by
    rw [subtreeSize_eq_one_add_children (by omega), show lChild 3 = 7 from rfl,
      show rChild 3 = 8 from rfl, h7, h8]
  have h1 : subtreeSize 10 1 = 6 := by
    rw [subtreeSize_eq_one_add_children (by omega), show lChild 1 = 3 from rfl,
      show rChild 1 = 4 from rfl, h3, h4]
  exact ⟨h1, h3, h4, h5, h6, h7, h8, h9, h11, h13⟩

private theorem walkthrough_step0_sort :
    sortTagged (roundRobinDim (by norm_num : 0 < 2)) (walkthroughPts.map (0, ·)) =
      [(0, pt2 10 15), (0, pt2 15 43), (0, pt2 25 54), (0, pt2 40 33), (0, pt2 44 58),
       (0, pt2 45 40), (0, pt2 46 63), (0, pt2 53 67), (0, pt2 62 69), (0, pt2 68 21)] := by
  apply sortTagged_eq_of_pairwise_kdLT
  · simp only [walkthroughPts, List.map_cons, List.map_nil]
    decide +kernel
  · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, kdLT_iff, pt2, roundRobinDim_val, level_zero]
    norm_num

private theorem walkthrough_step0_update :
    updateTags 0
      [(0, pt2 10 15), (0, pt2 15 43), (0, pt2 25 54), (0, pt2 40 33), (0, pt2 44 58),
       (0, pt2 45 40), (0, pt2 46 63), (0, pt2 53 67), (0, pt2 62 69), (0, pt2 68 21)] =
      [(1, pt2 10 15), (1, pt2 15 43), (1, pt2 25 54), (1, pt2 40 33), (1, pt2 44 58),
       (1, pt2 45 40), (0, pt2 46 63), (2, pt2 53 67), (2, pt2 62 69), (2, pt2 68 21)] := by
  have hF := walkthrough_fullTreeSizes
  have hss := walkthrough_subtreeSizes
  have hsb0 : sbFormula 10 0 0 = 0 := by rw [sbFormula_of_le 10 0 0 (by omega), hF.1]
  have hpiv0 : sbFormula 10 0 0 + ssFormula 10 (lChild 0) = 6 := by
    rw [hsb0, lChild_zero, ssFormula_eq_subtreeSize, hss.1]
  apply List.ext_getElem
  · rw [length_updateTags]; rfl
  · intro i h1 h2
    rw [getElem_updateTags]
    have hi : i < 10 := by simpa using h2
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.1]) (by rw [hpiv0]; omega), lChild_zero]
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.1]; omega) (by rw [hpiv0]; omega), lChild_zero]
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.1]; omega) (by rw [hpiv0]; omega), lChild_zero]
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.1]; omega) (by rw [hpiv0]; omega), lChild_zero]
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.1]; omega) (by rw [hpiv0]; omega), lChild_zero]
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.1]; omega) (by rw [hpiv0]; omega), lChild_zero]
    · dsimp; rw [updateTagAt_of_eq_pivot (by rw [hF.1]; omega) (by rw [hpiv0])]
    · dsimp; rw [updateTagAt_of_gt_pivot (by rw [hF.1]; omega) (by rw [hpiv0]; omega), rChild_zero]
    · dsimp; rw [updateTagAt_of_gt_pivot (by rw [hF.1]; omega) (by rw [hpiv0]; omega), rChild_zero]
    · dsimp; rw [updateTagAt_of_gt_pivot (by rw [hF.1]; omega) (by rw [hpiv0]; omega), rChild_zero]
    · omega

private theorem walkthrough_step1_sort :
    sortTagged (roundRobinDim (by norm_num : 0 < 2))
      [(1, pt2 10 15), (1, pt2 15 43), (1, pt2 25 54), (1, pt2 40 33), (1, pt2 44 58),
       (1, pt2 45 40), (0, pt2 46 63), (2, pt2 53 67), (2, pt2 62 69), (2, pt2 68 21)] =
      [(0, pt2 46 63), (1, pt2 10 15), (1, pt2 40 33), (1, pt2 45 40), (1, pt2 15 43),
       (1, pt2 25 54), (1, pt2 44 58), (2, pt2 68 21), (2, pt2 53 67), (2, pt2 62 69)] := by
  have hl := walkthrough_levels
  apply sortTagged_eq_of_pairwise_kdLT
  · decide +kernel
  · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, kdLT_iff, pt2, roundRobinDim_val,
      hl.1, hl.2.1, hl.2.2.1]
    norm_num

private theorem walkthrough_step1_update :
    updateTags 1
      [(0, pt2 46 63), (1, pt2 10 15), (1, pt2 40 33), (1, pt2 45 40), (1, pt2 15 43),
       (1, pt2 25 54), (1, pt2 44 58), (2, pt2 68 21), (2, pt2 53 67), (2, pt2 62 69)] =
      [(0, pt2 46 63), (3, pt2 10 15), (3, pt2 40 33), (3, pt2 45 40), (1, pt2 15 43),
       (4, pt2 25 54), (4, pt2 44 58), (5, pt2 68 21), (2, pt2 53 67), (6, pt2 62 69)] := by
  have hL := walkthrough_numLevels
  have hl := walkthrough_levels
  have hF := walkthrough_fullTreeSizes
  have hss := walkthrough_subtreeSizes
  have hsb1 : sbFormula 10 1 1 = 1 := by rw [sbFormula_of_le 10 1 1 (by omega), hF.2.1]
  have hsb2 : sbFormula 10 2 1 = 7 := by
    rw [sbFormula_succ (by rw [hL]; omega) hl.2.1, hsb1, hss.1]
  have hpiv1 : sbFormula 10 1 1 + ssFormula 10 (lChild 1) = 4 := by
    rw [hsb1, show lChild 1 = 3 from rfl, ssFormula_eq_subtreeSize, hss.2.1]
  have hpiv2 : sbFormula 10 2 1 + ssFormula 10 (lChild 2) = 8 := by
    rw [hsb2, show lChild 2 = 5 from rfl, ssFormula_eq_subtreeSize, hss.2.2.2.1]
  apply List.ext_getElem
  · rw [length_updateTags]; rfl
  · intro i h1 h2
    rw [getElem_updateTags]
    have hi : i < 10 := by simpa using h2
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · dsimp; rw [updateTagAt_of_lt (by rw [hF.2.1]; omega)]
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.2.1]) (by rw [hpiv1]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.2.1]; omega) (by rw [hpiv1]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.2.1]; omega) (by rw [hpiv1]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_eq_pivot (by rw [hF.2.1]; omega) (by rw [hpiv1])]
    · dsimp; rw [updateTagAt_of_gt_pivot (by rw [hF.2.1]; omega) (by rw [hpiv1]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_gt_pivot (by rw [hF.2.1]; omega) (by rw [hpiv1]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.2.1]; omega) (by rw [hpiv2]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_eq_pivot (by rw [hF.2.1]; omega) (by rw [hpiv2])]
    · dsimp; rw [updateTagAt_of_gt_pivot (by rw [hF.2.1]; omega) (by rw [hpiv2]; omega)]; rfl
    · omega

private theorem walkthrough_step2_sort :
    sortTagged (roundRobinDim (by norm_num : 0 < 2))
      [(0, pt2 46 63), (3, pt2 10 15), (3, pt2 40 33), (3, pt2 45 40), (1, pt2 15 43),
       (4, pt2 25 54), (4, pt2 44 58), (5, pt2 68 21), (2, pt2 53 67), (6, pt2 62 69)] =
      [(0, pt2 46 63), (1, pt2 15 43), (2, pt2 53 67), (3, pt2 10 15), (3, pt2 40 33),
       (3, pt2 45 40), (4, pt2 25 54), (4, pt2 44 58), (5, pt2 68 21), (6, pt2 62 69)] := by
  have hl := walkthrough_levels
  apply sortTagged_eq_of_pairwise_kdLT
  · decide +kernel
  · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, kdLT_iff, pt2, roundRobinDim_val,
      hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1,
      hl.2.2.2.2.2.2.1]
    norm_num

private theorem walkthrough_step2_update :
    updateTags 2
      [(0, pt2 46 63), (1, pt2 15 43), (2, pt2 53 67), (3, pt2 10 15), (3, pt2 40 33),
       (3, pt2 45 40), (4, pt2 25 54), (4, pt2 44 58), (5, pt2 68 21), (6, pt2 62 69)] =
      [(0, pt2 46 63), (1, pt2 15 43), (2, pt2 53 67), (7, pt2 10 15), (3, pt2 40 33),
       (8, pt2 45 40), (9, pt2 25 54), (4, pt2 44 58), (5, pt2 68 21), (6, pt2 62 69)] := by
  have hL := walkthrough_numLevels
  have hl := walkthrough_levels
  have hF := walkthrough_fullTreeSizes
  have hss := walkthrough_subtreeSizes
  have hsb3 : sbFormula 10 3 2 = 3 := by rw [sbFormula_of_le 10 3 2 (by omega), hF.2.2]
  have hsb4 : sbFormula 10 4 2 = 6 := by
    rw [sbFormula_succ (by rw [hL]; omega) hl.2.2.2.1, hsb3, hss.2.1]
  have hsb5 : sbFormula 10 5 2 = 8 := by
    rw [sbFormula_succ (by rw [hL]; omega) hl.2.2.2.2.1, hsb4, hss.2.2.1]
  have hsb6 : sbFormula 10 6 2 = 9 := by
    rw [sbFormula_succ (by rw [hL]; omega) hl.2.2.2.2.2.1, hsb5, hss.2.2.2.1]
  have hpiv3 : sbFormula 10 3 2 + ssFormula 10 (lChild 3) = 4 := by
    rw [hsb3, show lChild 3 = 7 from rfl, ssFormula_eq_subtreeSize, hss.2.2.2.2.2.1]
  have hpiv4 : sbFormula 10 4 2 + ssFormula 10 (lChild 4) = 7 := by
    rw [hsb4, show lChild 4 = 9 from rfl, ssFormula_eq_subtreeSize, hss.2.2.2.2.2.2.2.1]
  have hpiv5 : sbFormula 10 5 2 + ssFormula 10 (lChild 5) = 8 := by
    rw [hsb5, show lChild 5 = 11 from rfl, ssFormula_eq_subtreeSize, hss.2.2.2.2.2.2.2.2.1]
  have hpiv6 : sbFormula 10 6 2 + ssFormula 10 (lChild 6) = 9 := by
    rw [hsb6, show lChild 6 = 13 from rfl, ssFormula_eq_subtreeSize, hss.2.2.2.2.2.2.2.2.2]
  apply List.ext_getElem
  · rw [length_updateTags]; rfl
  · intro i h1 h2
    rw [getElem_updateTags]
    have hi : i < 10 := by simpa using h2
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · dsimp; rw [updateTagAt_of_lt (by rw [hF.2.2]; omega)]
    · dsimp; rw [updateTagAt_of_lt (by rw [hF.2.2]; omega)]
    · dsimp; rw [updateTagAt_of_lt (by rw [hF.2.2]; omega)]
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.2.2]) (by rw [hpiv3]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_eq_pivot (by rw [hF.2.2]; omega) (by rw [hpiv3])]
    · dsimp; rw [updateTagAt_of_gt_pivot (by rw [hF.2.2]; omega) (by rw [hpiv3]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_lt_pivot (by rw [hF.2.2]; omega) (by rw [hpiv4]; omega)]; rfl
    · dsimp; rw [updateTagAt_of_eq_pivot (by rw [hF.2.2]; omega) (by rw [hpiv4])]
    · dsimp; rw [updateTagAt_of_eq_pivot (by rw [hF.2.2]; omega) (by rw [hpiv5])]
    · dsimp; rw [updateTagAt_of_eq_pivot (by rw [hF.2.2]; omega) (by rw [hpiv6])]
    · omega

private theorem walkthrough_final_sort :
    sortTagged (roundRobinDim (by norm_num : 0 < 2))
      [(0, pt2 46 63), (1, pt2 15 43), (2, pt2 53 67), (7, pt2 10 15), (3, pt2 40 33),
       (8, pt2 45 40), (9, pt2 25 54), (4, pt2 44 58), (5, pt2 68 21), (6, pt2 62 69)] =
      [(0, pt2 46 63), (1, pt2 15 43), (2, pt2 53 67), (3, pt2 40 33), (4, pt2 44 58),
       (5, pt2 68 21), (6, pt2 62 69), (7, pt2 10 15), (8, pt2 45 40), (9, pt2 25 54)] := by
  apply sortTagged_eq_of_pairwise_kdLT
  · decide +kernel
  · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, kdLT_iff]
    norm_num

/-- **Section 5 Walkthrough Exact Verification (`main.tex:581-715`)**:
running `parallelKDTreeBuild` (and `parallelKDTreeBuildOpt`) on the paper's 10 `int2` points
reproduces every intermediate stage and produces the exact final array reported in
`main.tex:706-711`. -/
theorem walkthrough_final_build :
    parallelKDTreeBuild (by norm_num : 0 < 2) walkthroughPts = walkthroughExpectedFinal := by
  rw [← parallelKDTreeBuildOpt_eq, parallelKDTreeBuildOpt_of_pos _ (by decide)]
  have hlen : walkthroughPts.length = 10 := rfl
  rw [hlen, walkthrough_numLevels]
  change (sortTagged (roundRobinDim (by norm_num : 0 < 2))
    (runParallelSteps (roundRobinDim (by norm_num : 0 < 2)) (walkthroughPts.map (0, ·)) 3)).map
      Prod.snd = walkthroughExpectedFinal
  rw [runParallelSteps_succ, runParallelSteps_succ, runParallelSteps_succ, runParallelSteps_zero,
    walkthrough_step0_sort, walkthrough_step0_update, walkthrough_step1_sort,
    walkthrough_step1_update, walkthrough_step2_sort, walkthrough_step2_update,
    walkthrough_final_sort]
  rfl

/-- **Non-Degenerate Intended-Domain Witness**:
on the paper's 10-point 2D dataset (`N = 10`, `k = 2`, `numLevels 10 = 4`), both the
round-robin builder and the split-widest-dimension builder produce genuine left-balanced
complete k-d trees permuting `walkthroughPts`. -/
theorem walkthrough_nondegenerate_witness :
    let hk : 0 < 2 := by norm_num
    walkthroughPts.length = 10 ∧
    numLevels walkthroughPts.length = 4 ∧
    parallelKDTreeBuild hk walkthroughPts = walkthroughExpectedFinal ∧
    IsRoundRobinKDTree hk walkthroughExpectedFinal ∧
    IsLeftBalancedAt 10 0 (toBinaryTree walkthroughExpectedFinal) ∧
    List.Perm (parallelKDTreeBuildWidest hk walkthroughPts) walkthroughPts ∧
    IsWidestDimKDTree hk (parallelKDTreeBuildWidest hk walkthroughPts) ∧
    IsLeftBalancedAt 10 0 (toBinaryTree (parallelKDTreeBuildWidest hk walkthroughPts)) := by
  have hrr := parallelKDTreeBuild_correct (by norm_num : 0 < 2) walkthroughPts
  have hw := parallelKDTreeBuildWidest_correct (by norm_num : 0 < 2) walkthroughPts
  rw [walkthrough_final_build] at hrr
  exact ⟨rfl, walkthrough_numLevels, walkthrough_final_build, hrr.2.1, hrr.2.2,
    hw.1, hw.2.1, hw.2.2⟩

end Papers.arxiv_2211_00120
