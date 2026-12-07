module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Budgeted
   Dynamic Trace Structures for Token-Efficient Sequential Computation", arXiv:2605.22879,
   https://arxiv.org/abs/2605.22879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.SymmDiff
public import Papers.arxiv_2605_22879.BalancedTraceGraph

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Soft-Capped Append Logs, Observation Registries, and Delta Overlays

This module formalizes the auxiliary data structures of `arXiv:2605.22879` (*Budgeted Dynamic
Trace Structures for Token-Efficient Sequential Computation*):

- Section 3.7 & Section 4.3 (`main.tex:448-483`, `613-653`): Definition 3.3 (`SoftCappedLog`),
  Algorithm 4 (`\label{alg:softcap}`, `enforceSoftCap`, `appendSoftCap`), Lemma 3.4
  (`newest_entry_preservation`), and Proposition 4.2 (`amortized_trimming` and
  `amortized_trimming_after_enforceSoftCap`).
- Section 3.8 & Section 4.4 (`main.tex:484-508`, `654-685`): Definition 3.5 (`ObsMode`,
  `EffectiveMode`, `effectiveMode`), `ObservationRegistry`, Algorithm 5 (`\label{alg:registry}`,
  `registerTimed`), idempotence, exact/recursive dominance, unregistration, separator-namespace
  notification projection (`projectNotifications`), and `O(k log k)` timed sorting/deduplication.
- Section 3.9 & Section 4.5 (`main.tex:509-527`, `686-712`): `DeltaOverlay`, exact key-value
  operations (`add`, `update`, `delete`, `moveUpdate`, `inexact`), rename reporting, and Lemma 4.3
  (`overlay_exactness`) proving exactness against both the underlying ground-truth store and the
  overlay's internal baseline/current maps.
-/

public section

namespace Papers.arxiv_2605_22879

open Asymptotics Cslib Cslib.Algorithms.Lean

/-! ### Soft-capped append logs (§3.7, §4.3: Def 3.3, Lem 3.4, Alg 4, Prop 4.2) -/

/-- **Definition 3.3 (Soft-capped log, `main.tex:460-465`)**: a log sequence `entries` with hard
byte cap `hardCap`, soft ratio `softRatio`, and byte-length function `bytes`. -/
@[ext]
structure SoftCappedLog (α : Type*) where
  /-- Current ordered sequence of retained log entries (oldest first, newest last). -/
  entries : List α
  /-- Hard byte cap `M`. -/
  hardCap : ℕ
  /-- Soft trim ratio `ρ`. -/
  softRatio : ℝ
  /-- Byte-length measurement `|x|_bytes`. -/
  bytes : α → ℕ

/-- Total byte length `|L|_bytes` of a log sequence. -/
def logBytes {α : Type*} (bytes : α → ℕ) (L : List α) : ℕ :=
  (L.map bytes).sum

/-- `logBytes` of the empty log is `0`. -/
@[simp]
theorem logBytes_nil {α : Type*} (bytes : α → ℕ) : logBytes bytes [] = 0 := by rfl

/-- `logBytes` on `cons`. -/
@[simp]
theorem logBytes_cons {α : Type*} (bytes : α → ℕ) (x : α) (L : List α) :
    logBytes bytes (x :: L) = bytes x + logBytes bytes L := by rfl

/-- `logBytes` is additive over concatenation. -/
@[simp]
theorem logBytes_append {α : Type*} (bytes : α → ℕ) (L₁ L₂ : List α) :
    logBytes bytes (L₁ ++ L₂) = logBytes bytes L₁ + logBytes bytes L₂ := by
  simp [logBytes, List.map_append, List.sum_append]

/-- Trimming loop of Algorithm 4 (`main.tex:631-633`): removes oldest entries from the front while
`|L|_bytes > target` and `L` has more than one item. -/
def trimToTarget {α : Type*} (bytes : α → ℕ) (target : ℕ) : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if logBytes bytes (x :: y :: rest) ≤ target then
      x :: y :: rest
    else
      trimToTarget bytes target (y :: rest)

/-- Timed version of `trimToTarget` charging `1` tick per removed oldest item (Table 1, `O(t)`
for `t` removed items). -/
def trimToTargetTimed {α : Type*} (bytes : α → ℕ) (target : ℕ) : List α → TimeM ℕ (List α)
  | [] => pure []
  | [x] => pure [x]
  | x :: y :: rest =>
    if logBytes bytes (x :: y :: rest) ≤ target then
      pure (x :: y :: rest)
    else do
      TimeM.tick 1
      trimToTargetTimed bytes target (y :: rest)

/-- Exact correctness and linear-in-removed-items time bound for `trimToTargetTimed`. -/
theorem trimToTargetTimed_spec {α : Type*} (bytes : α → ℕ) (target : ℕ) (L : List α) :
    (trimToTargetTimed bytes target L).ret = trimToTarget bytes target L ∧
    (trimToTargetTimed bytes target L).time + (trimToTarget bytes target L).length = L.length := by
  induction L with
  | nil => simp [trimToTargetTimed, trimToTarget]
  | cons x xs ih =>
    cases xs with
    | nil => simp [trimToTargetTimed, trimToTarget]
    | cons y rest =>
      unfold trimToTargetTimed trimToTarget
      split_ifs
      · simp
      · obtain ⟨hret, htime⟩ := ih
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
          List.length_cons] at hret htime ⊢
        exact ⟨hret, by omega⟩

/-- `trimToTarget` preserves the newest (last) entry of any list. -/
theorem trimToTarget_getLast? {α : Type*} (bytes : α → ℕ) (target : ℕ) (L : List α) :
    (trimToTarget bytes target L).getLast? = L.getLast? := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      unfold trimToTarget
      split_ifs
      · rfl
      · simpa using ih

/-- After `trimToTarget`, either total bytes are at most `target`, or only the single newest item
remains (whose byte size is at most `target` whenever `bytes last ≤ target`). -/
theorem logBytes_trimToTarget_le {α : Type*} (bytes : α → ℕ) (target : ℕ) :
    ∀ (L : List α) (x : α), L.getLast? = some x → bytes x ≤ target →
      logBytes bytes (trimToTarget bytes target L) ≤ target
  | [], _, hlast, _ => by simp at hlast
  | [a], x, hlast, hx => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    simpa [trimToTarget] using hx
  | a :: b :: rest, x, hlast, hx => by
    unfold trimToTarget
    split_ifs with hle
    · exact hle
    · exact logBytes_trimToTarget_le bytes target (b :: rest) x (by simpa using hlast) hx

/-- **Algorithm 4 (`\label{alg:softcap}`, `main.tex:622-637`)**: enforce the soft byte cap after
appending newest item `x`, setting target `T = max ⌊ρ M⌋ |x|_bytes`. -/
noncomputable def enforceSoftCap {α : Type*} (bytes : α → ℕ) (M : ℕ) (ρ : ℝ)
    (L : List α) (x : α) : List α :=
  if logBytes bytes L ≤ M then
    L
  else
    trimToTarget bytes (max ⌊ρ * (M : ℝ)⌋₊ (bytes x)) L

/-- Append item `x` to a `SoftCappedLog` and run `enforceSoftCap` (Definition 3.3, Algorithm 4). -/
noncomputable def appendSoftCap {α : Type*} (log : SoftCappedLog α) (x : α) : SoftCappedLog α :=
  { log with entries := enforceSoftCap log.bytes log.hardCap log.softRatio (log.entries ++ [x]) x }

/-- **Lemma 3.4 (Newest-entry preservation, `main.tex:467-476`)**:
soft-cap enforcement never removes the item `x` most recently appended to the back of the log. -/
theorem newest_entry_preservation {α : Type*} (log : SoftCappedLog α) (x : α) :
    (appendSoftCap log x).entries.getLast? = some x ∧ x ∈ (appendSoftCap log x).entries := by
  have hlast : (appendSoftCap log x).entries.getLast? = some x := by
    unfold appendSoftCap enforceSoftCap
    dsimp only
    split_ifs
    · simp
    · rw [trimToTarget_getLast?]
      simp
  exact ⟨hlast, List.mem_of_getLast? hlast⟩

/-- When an overflow triggers trimming (`|L ++ [x]|_bytes > M`), `enforceSoftCap` reduces total
bytes to at most `max ⌊ρ M⌋₊ |x|_bytes` (and hence `≤ max (ρ M) |x|_bytes` for `0 ≤ ρ`). -/
theorem enforceSoftCap_bytes_le {α : Type*} (bytes : α → ℕ) (M : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (L : List α) (x : α) (hover : M < logBytes bytes (L ++ [x])) :
    logBytes bytes (enforceSoftCap bytes M ρ (L ++ [x]) x) ≤ max ⌊ρ * (M : ℝ)⌋₊ (bytes x) ∧
    (logBytes bytes (enforceSoftCap bytes M ρ (L ++ [x]) x) : ℝ) ≤
      max (ρ * (M : ℝ)) (bytes x : ℝ) := by
  unfold enforceSoftCap
  have hnot : ¬ logBytes bytes (L ++ [x]) ≤ M := by omega
  rw [ite_eq_right hnot]
  have hnat : logBytes bytes (trimToTarget bytes (max ⌊ρ * (M : ℝ)⌋₊ (bytes x)) (L ++ [x])) ≤
      max ⌊ρ * (M : ℝ)⌋₊ (bytes x) :=
    logBytes_trimToTarget_le bytes _ (L ++ [x]) x (by simp) (le_max_right _ _)
  refine ⟨hnat, ?_⟩
  have hcast : (logBytes bytes (trimToTarget bytes (max ⌊ρ * (M : ℝ)⌋₊ (bytes x)) (L ++ [x])) : ℝ)
      ≤ max (⌊ρ * (M : ℝ)⌋₊ : ℝ) (bytes x : ℝ) := by
    exact_mod_cast hnat
  have hfloor : (⌊ρ * (M : ℝ)⌋₊ : ℝ) ≤ ρ * (M : ℝ) := Nat.floor_le (by positivity)
  exact hcast.trans (max_le_max_right _ hfloor)

/-- **Proposition 4.2 (Amortized trimming, `main.tex:639-652`)**:
assuming each appended item has byte length at most `Δ > 0` and `ρ < 1`, after a trim
reaching total byte length at most `ρ M`, appending at most `⌊(1 - ρ) M / Δ⌋₊` items cannot
overflow `M`; equivalently, at least `⌊(1 - ρ) M / Δ⌋₊ + 1` (hence at least
`⌊(1 - ρ) M / Δ⌋₊`) further appends are required before another overflow is forced. -/
theorem amortized_trimming {α : Type*} (bytes : α → ℕ) (M Δ : ℕ) {ρ : ℝ}
    (hΔ : 0 < Δ) (hρ1 : ρ < 1)
    {L₀ : List α} (htrim : (logBytes bytes L₀ : ℝ) ≤ ρ * (M : ℝ))
    {ys : List α} (hbound : ∀ y ∈ ys, bytes y ≤ Δ) :
    (ys.length ≤ ⌊(1 - ρ) * (M : ℝ) / (Δ : ℝ)⌋₊ → logBytes bytes (L₀ ++ ys) ≤ M) ∧
    (M < logBytes bytes (L₀ ++ ys) → ⌊(1 - ρ) * (M : ℝ) / (Δ : ℝ)⌋₊ + 1 ≤ ys.length) := by
  have hys_le : logBytes bytes ys ≤ ys.length * Δ := by
    induction ys with
    | nil => simp
    | cons y rest ih =>
      simp only [logBytes_cons, List.length_cons, Nat.succ_mul]
      have hy : bytes y ≤ Δ := hbound y List.mem_cons_self
      have hr : logBytes bytes rest ≤ rest.length * Δ :=
        ih fun z hz => hbound z (List.mem_cons_of_mem _ hz)
      omega
  have hno_over : ys.length ≤ ⌊(1 - ρ) * (M : ℝ) / (Δ : ℝ)⌋₊ →
      logBytes bytes (L₀ ++ ys) ≤ M := by
    intro hlen
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    have hnonneg : 0 ≤ (1 - ρ) * (M : ℝ) / (Δ : ℝ) := by
      have : 0 ≤ 1 - ρ := by linarith
      positivity
    have hlenR : (ys.length : ℝ) ≤ (1 - ρ) * (M : ℝ) / (Δ : ℝ) :=
      (Nat.cast_le.mpr hlen).trans (Nat.floor_le hnonneg)
    have hmul : (ys.length : ℝ) * (Δ : ℝ) ≤ (1 - ρ) * (M : ℝ) :=
      (le_div_iff₀ hΔpos).mp hlenR
    have hysR : (logBytes bytes ys : ℝ) ≤ (ys.length : ℝ) * (Δ : ℝ) := by exact_mod_cast hys_le
    have htotR : (logBytes bytes (L₀ ++ ys) : ℝ) ≤ (M : ℝ) := by
      rw [logBytes_append, Nat.cast_add]
      linarith
    exact_mod_cast htotR
  refine ⟨hno_over, fun hover => ?_⟩
  by_contra hlt
  have hle : ys.length ≤ ⌊(1 - ρ) * (M : ℝ) / (Δ : ℝ)⌋₊ := by omega
  have := hno_over hle
  omega

/-- Direct composition of Proposition 4.2 with Algorithm 4 (`appendSoftCap`): whenever an overflow
trims to target `≤ ρ M` (i.e. `|x|_bytes ≤ ρ M`), at least `⌊(1 - ρ) M / Δ⌋₊ + 1` subsequent
appends of items of byte length `≤ Δ` are required before another overflow can occur. -/
theorem amortized_trimming_after_enforceSoftCap {α : Type*}
    (log : SoftCappedLog α) (Δ : ℕ) (hΔ : 0 < Δ)
    (hρ0 : 0 ≤ log.softRatio) (hρ1 : log.softRatio < 1)
    (x : α) (hover : log.hardCap < logBytes log.bytes (log.entries ++ [x]))
    (hx : (log.bytes x : ℝ) ≤ log.softRatio * (log.hardCap : ℝ))
    {ys : List α} (hbound : ∀ y ∈ ys, log.bytes y ≤ Δ)
    (hnext : log.hardCap < logBytes log.bytes ((appendSoftCap log x).entries ++ ys)) :
    ⌊(1 - log.softRatio) * (log.hardCap : ℝ) / (Δ : ℝ)⌋₊ + 1 ≤ ys.length := by
  have htrim_max := (enforceSoftCap_bytes_le log.bytes log.hardCap hρ0 log.entries x hover).2
  have htrim : (logBytes log.bytes (appendSoftCap log x).entries : ℝ) ≤
      log.softRatio * (log.hardCap : ℝ) :=
    htrim_max.trans (max_le le_rfl hx)
  exact (amortized_trimming log.bytes log.hardCap Δ hΔ hρ1 htrim hbound).2 hnext

/-! ### Universe-polymorphic `O(k log k)` sorting and deduplication -/

/-- Recursive top-down merge sort on arbitrary linearly ordered types in `TimeM ℕ`. -/
def mergeSortTimed {α : Type*} [LinearOrder α] : List α → TimeM ℕ (List α)
  | [] => pure []
  | [x] => pure [x]
  | x :: y :: rest =>
    let xs := x :: y :: rest
    let mid := xs.length / 2
    have h1 : (xs.take mid).length < xs.length := by
      simp only [xs, mid, List.length_take, List.length_cons]
      omega
    have h2 : (xs.drop mid).length < xs.length := by
      simp only [xs, mid, List.length_drop, List.length_cons]
      omega
    do
      let l ← mergeSortTimed (xs.take mid)
      let r ← mergeSortTimed (xs.drop mid)
      BalancedTraceGraph.mergeSortedTimed l r
termination_by l => l.length

/-- Single-pass deduplication of an already sorted list in `TimeM ℕ`. -/
def dedupSortedTimed {α : Type*} [DecidableEq α] : List α → TimeM ℕ (List α)
  | [] => pure []
  | [x] => pure [x]
  | x :: y :: rest => do
    TimeM.tick 1
    let tail ← dedupSortedTimed (y :: rest)
    if x = y then pure tail else pure (x :: tail)

/-- Sort and deduplicate a list in `TimeM ℕ` (step 2 of Algorithm 5, `main.tex:666`). -/
def sortDedupTimed {α : Type*} [LinearOrder α] (xs : List α) : TimeM ℕ (List α) := do
  let sorted ← mergeSortTimed xs
  dedupSortedTimed sorted

private theorem clog2_half_le (n : ℕ) (hn : 2 ≤ n) : Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n := by
  have hle : n / 2 ≤ (n + 1) / 2 := Nat.div_le_div_right (Nat.le_succ n)
  have h1 : Nat.clog 2 (n / 2) ≤ Nat.clog 2 ((n + 1) / 2) := Nat.clog_mono_right 2 hle
  have h2 : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := Nat.clog_of_one_lt (by decide) (by omega)
  omega

private theorem clog2_ceil_half_le (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have heq : n - n / 2 = (n + 1) / 2 := by omega
  rw [heq]
  have h2 : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := Nat.clog_of_one_lt (by decide) (by omega)
  omega

/-- Correctness (`Perm`, `Pairwise (· ≤ ·)`) and `O(n log n)` time bound
`time ≤ n * Nat.clog 2 n` for `mergeSortTimed`. -/
theorem mergeSortTimed_spec {α : Type*} [LinearOrder α] (xs : List α) :
    List.Perm (mergeSortTimed xs).ret xs ∧
    (mergeSortTimed xs).ret.Pairwise (· ≤ ·) ∧
    (mergeSortTimed xs).time ≤ xs.length * Nat.clog 2 xs.length := by
  generalize hlen : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [mergeSortTimed]
    | cons x rest =>
      cases rest with
      | nil => simp [mergeSortTimed]
      | cons y tail =>
        set full := x :: y :: tail
        have hn2 : 2 ≤ n := by rw [← hlen]; simp [full]
        have h1len : (full.take (full.length / 2)).length = n / 2 := by
          rw [List.length_take, hlen]; omega
        have h2len : (full.drop (full.length / 2)).length = n - n / 2 := by
          rw [List.length_drop, hlen]
        have h1lt : n / 2 < n := by omega
        have h2lt : n - n / 2 < n := by omega
        obtain ⟨hpL, hsL, htL⟩ := ih (n / 2) h1lt (full.take (full.length / 2)) h1len
        obtain ⟨hpR, hsR, htR⟩ := ih (n - n / 2) h2lt (full.drop (full.length / 2)) h2len
        have hunfold : mergeSortTimed full =
            mergeSortTimed (full.take (full.length / 2)) >>= fun l =>
              mergeSortTimed (full.drop (full.length / 2)) >>= fun r =>
                BalancedTraceGraph.mergeSortedTimed l r := by
          rw [mergeSortTimed]
        rw [hunfold]
        set l := mergeSortTimed (full.take (full.length / 2))
        set r := mergeSortTimed (full.drop (full.length / 2))
        have hperm_m := BalancedTraceGraph.mergeSortedTimed_perm l.ret r.ret
        have hsort_m := BalancedTraceGraph.mergeSortedTimed_pairwise hsL hsR
        have htime_m := BalancedTraceGraph.mergeSortedTimed_time_le l.ret r.ret
        refine ⟨?_, ?_, ?_⟩
        · simp only [TimeM.ret_bind]
          exact hperm_m.trans ((hpL.append hpR).trans (by rw [List.take_append_drop]))
        · simp only [TimeM.ret_bind]
          exact hsort_m
        · simp only [TimeM.time_bind]
          have hll : l.ret.length = n / 2 := hpL.length_eq.trans h1len
          have hrl : r.ret.length = n - n / 2 := hpR.length_eq.trans h2len
          have hcl1 := clog2_half_le n hn2
          have hcl2 := clog2_ceil_half_le n hn2
          have hmul1 : n / 2 * Nat.clog 2 (n / 2) + n / 2 ≤ n / 2 * Nat.clog 2 n := by
            calc n / 2 * Nat.clog 2 (n / 2) + n / 2
                = n / 2 * (Nat.clog 2 (n / 2) + 1) := by ring
              _ ≤ n / 2 * Nat.clog 2 n := Nat.mul_le_mul_left _ hcl1
          have hmul2 : (n - n / 2) * Nat.clog 2 (n - n / 2) + (n - n / 2) ≤
              (n - n / 2) * Nat.clog 2 n := by
            calc (n - n / 2) * Nat.clog 2 (n - n / 2) + (n - n / 2)
                = (n - n / 2) * (Nat.clog 2 (n - n / 2) + 1) := by ring
              _ ≤ (n - n / 2) * Nat.clog 2 n := Nat.mul_le_mul_left _ hcl2
          have hsum_eq : n / 2 * Nat.clog 2 n + (n - n / 2) * Nat.clog 2 n = n * Nat.clog 2 n := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.div_le_self n 2)]
          omega

private theorem dedupSortedTimed_spec {α : Type*} [LinearOrder α] {xs : List α}
    (hsort : xs.Pairwise (· ≤ ·)) :
    (∀ a, a ∈ (dedupSortedTimed xs).ret ↔ a ∈ xs) ∧
    (dedupSortedTimed xs).ret.Pairwise (· < ·) ∧
    (dedupSortedTimed xs).ret.length ≤ xs.length ∧
    (dedupSortedTimed xs).time ≤ xs.length := by
  induction xs with
  | nil =>
    refine ⟨by simp [dedupSortedTimed], List.Pairwise.nil, by simp [dedupSortedTimed],
      by simp [dedupSortedTimed]⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      refine ⟨by simp [dedupSortedTimed], by simp [dedupSortedTimed], by simp [dedupSortedTimed],
        by simp [dedupSortedTimed]⟩
    | cons y tail =>
      obtain ⟨hx_le, hy_sort⟩ := List.pairwise_cons.mp hsort
      obtain ⟨hmem, hlt, hlen, htime⟩ := ih hy_sort
      unfold dedupSortedTimed
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]
        simp only [TimeM.ret_pure, TimeM.time_pure]
        refine ⟨?_, hlt, by simp only [List.length_cons] at hlen ⊢; omega,
          by simp only [List.length_cons] at htime ⊢; omega⟩
        intro a
        rw [hmem, hxy]
        simp
      · rw [ite_eq_right hxy]
        simp only [TimeM.ret_pure, TimeM.time_pure]
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hlt⟩,
          by simp only [List.length_cons] at hlen ⊢; omega,
          by simp only [List.length_cons] at htime ⊢; omega⟩
        · intro a
          simp [hmem]
        · intro z hz
          have hz_in : z ∈ y :: tail := (hmem z).mp hz
          have hxz_le : x ≤ z := hx_le z hz_in
          have hxy_lt : x < y := lt_of_le_of_ne (hx_le y List.mem_cons_self) hxy
          rcases List.mem_cons.mp hz_in with rfl | hzt
          · exact hxy_lt
          · exact lt_of_lt_of_le hxy_lt ((List.pairwise_cons.mp hy_sort).1 z hzt)

/-- Correctness (`Nodup`, strictly sorted, same elements) and `O(k log k)` time bound for
`sortDedupTimed`. -/
theorem sortDedupTimed_spec {α : Type*} [LinearOrder α] (xs : List α) :
    (∀ a, a ∈ (sortDedupTimed xs).ret ↔ a ∈ xs) ∧
    (sortDedupTimed xs).ret.Nodup ∧
    (sortDedupTimed xs).ret.Pairwise (· < ·) ∧
    (sortDedupTimed xs).ret.length ≤ xs.length ∧
    (sortDedupTimed xs).time ≤ xs.length * Nat.clog 2 xs.length + xs.length := by
  obtain ⟨hperm, hsort, htime_s⟩ := mergeSortTimed_spec xs
  obtain ⟨hmem, hlt, hlen, htime_d⟩ := dedupSortedTimed_spec hsort
  unfold sortDedupTimed
  simp only [TimeM.ret_bind, TimeM.time_bind]
  refine ⟨fun a => (hmem a).trans hperm.mem_iff, hlt.imp ne_of_lt, hlt,
    hlen.trans (le_of_eq hperm.length_eq), ?_⟩
  rw [hperm.length_eq] at htime_d
  omega

/-! ### Reference-counted observation registry (§3.8, §4.4: Def 3.5, Alg 5) -/

/-- Observation registration mode: `exact` or `recursive` (§3.8, `main.tex:490-491`). -/
inductive ObsMode where
  /-- Reports only changes to the exact registered key. -/
  | exact
  /-- Reports changes to the key and all descendants under the separator namespace. -/
  | recursive
  deriving DecidableEq, Repr

/-- Linear order on `ObsMode` (`exact < recursive`) for sorting registration lists. -/
instance instLinearOrderObsMode : LinearOrder ObsMode where
  le a b := match a, b with
    | .exact, _ => True
    | .recursive, .exact => False
    | .recursive, .recursive => True
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp
  le_antisymm a b := by cases a <;> cases b <;> simp
  le_total a b := by cases a <;> cases b <;> simp
  toDecidableLE a b := by
    cases a <;> cases b
    · exact isTrue trivial
    · exact isTrue trivial
    · exact isFalse (fun h => h)
    · exact isTrue trivial

/-- Effective observation mode exposed to the underlying event source (Definition 3.5). -/
inductive EffectiveMode where
  /-- No subscriber observes this key (`c_R = 0 ∧ c_E = 0`). -/
  | absent
  /-- At least one exact subscriber and no recursive subscriber (`c_R = 0 ∧ c_E > 0`). -/
  | exact
  /-- At least one recursive subscriber (`c_R > 0`, dominating exact). -/
  | recursive
  deriving DecidableEq, Repr

/-- **Definition 3.5 (Effective observation mode, `main.tex:496-500`)**:
recursive if `c_R > 0`, exact if `c_R = 0` and `c_E > 0`, and absent otherwise. -/
def effectiveMode (cE cR : ℕ) : EffectiveMode :=
  if 0 < cR then .recursive
  else if 0 < cE then .exact
  else .absent

/-- Reference-counted observation registry tracking per-subscriber `(key, mode)` sets together
with exact and recursive registration counters (§3.8). -/
@[ext]
structure ObservationRegistry (Sub K : Type*) where
  /-- Finite set of active subscribers. -/
  subscribers : Finset Sub
  /-- Registered `(key, mode)` pairs for each subscriber. -/
  subs : Sub → Finset (K × ObsMode)
  /-- Exact registration count `c_E(x)` by key. -/
  exactCount : K → ℕ
  /-- Recursive registration count `c_R(x)` by key. -/
  recursiveCount : K → ℕ

namespace ObservationRegistry

/-- Empty observation registry with zero counts. -/
def empty {Sub K : Type*} : ObservationRegistry Sub K where
  subscribers := ∅
  subs := fun _ => ∅
  exactCount := fun _ => 0
  recursiveCount := fun _ => 0

/-- Effective mode of key `k` in `reg` (Definition 3.5). -/
def effectiveModeAt {Sub K : Type*} (reg : ObservationRegistry Sub K) (k : K) : EffectiveMode :=
  effectiveMode (reg.exactCount k) (reg.recursiveCount k)

/-- Count consistency invariant: `exactCount` and `recursiveCount` equal the exact number of
subscribers holding each `(k, mode)` registration. -/
def CountConsistent {Sub K : Type*} [DecidableEq K]
    (reg : ObservationRegistry Sub K) : Prop :=
  (∀ s, s ∉ reg.subscribers → reg.subs s = ∅) ∧
  (∀ k, reg.exactCount k = (reg.subscribers.filter fun s => (k, .exact) ∈ reg.subs s).card) ∧
  (∀ k, reg.recursiveCount k = (reg.subscribers.filter fun s => (k, .recursive) ∈ reg.subs s).card)

/-- `empty` satisfies `CountConsistent`. -/
theorem countConsistent_empty {Sub K : Type*} [DecidableEq K] :
    (empty (Sub := Sub) (K := K)).CountConsistent := by
  refine ⟨fun _ _ => rfl, fun _ => by simp [empty], fun _ => by simp [empty]⟩

/-- Every subscriber has empty registration set in `ObservationRegistry.empty`. -/
theorem empty_subs {Sub K : Type*} (s : Sub) :
    (empty (Sub := Sub) (K := K)).subs s = ∅ := by rfl

/-- Register a single `(k, m)` pair for subscriber `s`, incrementing the counter only if not
already registered by `s` (inner loop body of Algorithm 5, `main.tex:668-672`). -/
def registerOne {Sub K : Type*} [DecidableEq Sub] [DecidableEq K]
    (reg : ObservationRegistry Sub K) (s : Sub) (km : K × ObsMode) :
    ObservationRegistry Sub K :=
  if km ∈ reg.subs s then
    reg
  else
    { subscribers := insert s reg.subscribers
      subs := fun s' => if s' = s then insert km (reg.subs s) else reg.subs s'
      exactCount := fun k =>
        if km = (k, .exact) then reg.exactCount k + 1 else reg.exactCount k
      recursiveCount := fun k =>
        if km = (k, .recursive) then reg.recursiveCount k + 1 else reg.recursiveCount k }

/-- `registerOne` preserves `CountConsistent`. -/
theorem CountConsistent.registerOne {Sub K : Type*} [DecidableEq Sub] [DecidableEq K]
    {reg : ObservationRegistry Sub K} (hc : reg.CountConsistent) (s : Sub) (km : K × ObsMode) :
    (reg.registerOne s km).CountConsistent := by
  unfold ObservationRegistry.registerOne
  by_cases hmem : km ∈ reg.subs s
  · rw [ite_eq_left hmem]; exact hc
  · rw [ite_eq_right hmem]
    obtain ⟨hdom, heC, hrC⟩ := hc
    refine ⟨?_, ?_, ?_⟩
    · intro s' hs'
      dsimp only at hs' ⊢
      have hne : s' ≠ s := by
        rintro rfl
        exact hs' (Finset.mem_insert_self s' _)
      have hnot : s' ∉ reg.subscribers := fun h => hs' (Finset.mem_insert_of_mem h)
      rw [ite_eq_right hne]
      exact hdom s' hnot
    · intro k
      dsimp only
      by_cases hkm : km = (k, .exact)
      · rw [ite_eq_left hkm, heC k]
        have hfilt : (insert s reg.subscribers).filter (fun s' =>
            (k, .exact) ∈ (if s' = s then insert km (reg.subs s) else reg.subs s')) =
            insert s (reg.subscribers.filter fun s' => (k, .exact) ∈ reg.subs s') := by
          ext s'
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hs' : s' = s
          · subst hs'
            simp [hkm]
          · simp [hs']
        rw [hfilt, Finset.card_insert_of_notMem]
        simp only [Finset.mem_filter, not_and]
        intro _
        exact hkm ▸ hmem
      · rw [ite_eq_right hkm, heC k]
        congr 1
        ext s'
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hs' : s' = s
        · subst hs'
          have hnot : (k, .exact) ≠ km := Ne.symm hkm
          simp only [↓reduceIte, Finset.mem_insert, hnot, false_or, true_or, true_and]
          exact ⟨And.right, fun hm => ⟨by
            by_contra hns
            have := hdom s' hns
            rw [this] at hm
            simp at hm, hm⟩⟩
        · simp [hs']
    · intro k
      dsimp only
      by_cases hkm : km = (k, .recursive)
      · rw [ite_eq_left hkm, hrC k]
        have hfilt : (insert s reg.subscribers).filter (fun s' =>
            (k, .recursive) ∈ (if s' = s then insert km (reg.subs s) else reg.subs s')) =
            insert s (reg.subscribers.filter fun s' => (k, .recursive) ∈ reg.subs s') := by
          ext s'
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hs' : s' = s
          · subst hs'
            simp [hkm]
          · simp [hs']
        rw [hfilt, Finset.card_insert_of_notMem]
        simp only [Finset.mem_filter, not_and]
        intro _
        exact hkm ▸ hmem
      · rw [ite_eq_right hkm, hrC k]
        congr 1
        ext s'
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hs' : s' = s
        · subst hs'
          have hnot : (k, .recursive) ≠ km := Ne.symm hkm
          simp only [↓reduceIte, Finset.mem_insert, hnot, false_or, true_or, true_and]
          exact ⟨And.right, fun hm => ⟨by
            by_contra hns
            have := hdom s' hns
            rw [this] at hm
            simp at hm, hm⟩⟩
        · simp [hs']

/-- Loop of Algorithm 5 updating counters for each deduplicated `(key, mode)` pair in `TimeM ℕ`. -/
def registerLoopTimed {Sub K : Type*} [DecidableEq Sub] [DecidableEq K]
    (s : Sub) : List (K × ObsMode) → ObservationRegistry Sub K →
      TimeM ℕ (ObservationRegistry Sub K)
  | [], reg => pure reg
  | km :: rest, reg => do
    TimeM.tick 1
    registerLoopTimed s rest (reg.registerOne s km)

/-- **Algorithm 5 (`\label{alg:registry}`, `main.tex:661-676`)**: sort and deduplicate `K` (via
`sortDedupTimed` under lexicographic order), then register each `(key, mode)` for subscriber `s`,
updating reference counts and effective modes. -/
def registerTimed {Sub K : Type*} [DecidableEq Sub] [LinearOrder K]
    (reg : ObservationRegistry Sub K) (s : Sub) (Klist : List (K × ObsMode)) :
    TimeM ℕ (ObservationRegistry Sub K) :=
  let sd := sortDedupTimed (Klist.map toLex)
  let res := registerLoopTimed s (sd.ret.map ofLex) reg
  ⟨res.ret, sd.time + res.time⟩

private theorem registerLoopTimed_spec {Sub K : Type*} [DecidableEq Sub] [DecidableEq K]
    (s : Sub) (Klist : List (K × ObsMode)) (reg : ObservationRegistry Sub K) :
    (reg.CountConsistent → (registerLoopTimed s Klist reg).ret.CountConsistent) ∧
    ((registerLoopTimed s Klist reg).ret.subs s = reg.subs s ∪ Klist.toFinset) ∧
    (∀ s', s' ≠ s → (registerLoopTimed s Klist reg).ret.subs s' = reg.subs s') ∧
    (registerLoopTimed s Klist reg).time = Klist.length := by
  induction Klist generalizing reg with
  | nil =>
    refine ⟨fun hc => hc, by simp [registerLoopTimed], fun _ _ => rfl, rfl⟩
  | cons km rest ih =>
    unfold registerLoopTimed
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    obtain ⟨hcc, hsub_s, hsub_ne, htime⟩ := ih (reg.registerOne s km)
    have h1_s : (reg.registerOne s km).subs s = insert km (reg.subs s) := by
      unfold ObservationRegistry.registerOne
      by_cases h : km ∈ reg.subs s
      · rw [ite_eq_left h, Finset.insert_eq_of_mem h]
      · rw [ite_eq_right h]; simp
    have h1_ne : ∀ s', s' ≠ s → (reg.registerOne s km).subs s' = reg.subs s' := by
      intro s' hs'
      unfold ObservationRegistry.registerOne
      split_ifs
      · rfl
      · simp [hs']
    refine ⟨fun hc => hcc (hc.registerOne s km), ?_, ?_, by rw [htime, List.length_cons]; omega⟩
    · rw [hsub_s, h1_s, List.toFinset_cons]
      ext x
      simp
    · intro s' hs'
      rw [hsub_ne s' hs', h1_ne s' hs']

/-- Algorithm 5 preserves `CountConsistent`, registers exactly `Klist.toFinset` for subscriber `s`,
and runs in `O(|K| log |K|)` time (exact bound `|K| * clog₂ |K| + 2 * |K|`). -/
theorem registerTimed_spec {Sub K : Type*} [DecidableEq Sub] [LinearOrder K]
    (reg : ObservationRegistry Sub K) (s : Sub) (Klist : List (K × ObsMode)) :
    (reg.CountConsistent → (reg.registerTimed s Klist).ret.CountConsistent) ∧
    ((reg.registerTimed s Klist).ret.subs s = reg.subs s ∪ Klist.toFinset) ∧
    (∀ s', s' ≠ s → (reg.registerTimed s Klist).ret.subs s' = reg.subs s') ∧
    (reg.registerTimed s Klist).time ≤
      Klist.length * Nat.clog 2 Klist.length + 2 * Klist.length := by
  obtain ⟨hmem, _, _, hlen, htime_sd⟩ := sortDedupTimed_spec (Klist.map toLex)
  unfold registerTimed
  dsimp only
  obtain ⟨hcc, hsub_s, hsub_ne, htime_loop⟩ :=
    registerLoopTimed_spec s ((sortDedupTimed (Klist.map toLex)).ret.map ofLex) reg
  have hto : ((sortDedupTimed (Klist.map toLex)).ret.map ofLex).toFinset = Klist.toFinset := by
    ext km
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := (hmem x).mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
      exact hy
    · intro hkm
      exact ⟨toLex km, (hmem (toLex km)).mpr (List.mem_map_of_mem hkm), rfl⟩
  simp only [List.length_map] at hlen htime_sd htime_loop
  refine ⟨hcc, by rw [hsub_s, hto], hsub_ne, by omega⟩

/-- Idempotence of Algorithm 5 for a fixed subscriber (`main.tex:658-659`):
re-registering the same key list `Klist` for `s` leaves the entire registry unchanged. -/
theorem registerTimed_idempotent {Sub K : Type*} [DecidableEq Sub] [LinearOrder K]
    (reg : ObservationRegistry Sub K) (s : Sub) (Klist : List (K × ObsMode)) :
    ((reg.registerTimed s Klist).ret.registerTimed s Klist).ret =
      (reg.registerTimed s Klist).ret := by
  have hloop_id : ∀ (L : List (K × ObsMode)) (r : ObservationRegistry Sub K),
      (∀ km ∈ L, km ∈ r.subs s) → (registerLoopTimed s L r).ret = r := by
    intro L
    induction L with
    | nil => intro r _; rfl
    | cons km rest ih =>
      intro r hall
      have hkm : km ∈ r.subs s := hall km List.mem_cons_self
      have h1 : r.registerOne s km = r := by
        unfold ObservationRegistry.registerOne
        exact ite_eq_left hkm
      simp only [registerLoopTimed, TimeM.ret_bind, h1]
      exact ih r fun x hx => hall x (List.mem_cons_of_mem _ hx)
  unfold registerTimed
  dsimp only
  apply hloop_id
  intro km hkm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hkm
  have hx' := ((sortDedupTimed_spec (Klist.map toLex)).1 x).mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
  have hsub := (registerTimed_spec reg s Klist).2.1
  unfold registerTimed at hsub
  dsimp only at hsub
  rw [hsub]
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr hy)

/-- Effective-mode dominance theorem (Definition 3.5 & §3.8, `main.tex:496-507`):
under `CountConsistent`, `effectiveModeAt k` is `recursive` iff any subscriber observes `k`
recursively, `exact` iff no subscriber observes `k` recursively and some subscriber observes `k`
exactly, and `absent` iff no subscriber observes `k`. -/
theorem CountConsistent.effectiveModeAt_spec {Sub K : Type*} [DecidableEq K]
    {reg : ObservationRegistry Sub K} (hc : reg.CountConsistent) (k : K) :
    (reg.effectiveModeAt k = .recursive ↔ ∃ s, (k, .recursive) ∈ reg.subs s) ∧
    (reg.effectiveModeAt k = .exact ↔
      (∀ s, (k, .recursive) ∉ reg.subs s) ∧ ∃ s, (k, .exact) ∈ reg.subs s) ∧
    (reg.effectiveModeAt k = .absent ↔
      (∀ s, (k, .recursive) ∉ reg.subs s) ∧ ∀ s, (k, .exact) ∉ reg.subs s) := by
  obtain ⟨hdom, heC, hrC⟩ := hc
  have hRpos : 0 < reg.recursiveCount k ↔ ∃ s, (k, .recursive) ∈ reg.subs s := by
    rw [hrC k, Finset.card_pos]
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, (Finset.mem_filter.mp hs).2⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, Finset.mem_filter.mpr ⟨?_, hs⟩⟩
      by_contra hns
      rw [hdom s hns] at hs
      simp at hs
  have hEpos : 0 < reg.exactCount k ↔ ∃ s, (k, .exact) ∈ reg.subs s := by
    rw [heC k, Finset.card_pos]
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, (Finset.mem_filter.mp hs).2⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, Finset.mem_filter.mpr ⟨?_, hs⟩⟩
      by_contra hns
      rw [hdom s hns] at hs
      simp at hs
  unfold effectiveModeAt effectiveMode
  refine ⟨?_, ?_, ?_⟩
  · by_cases hR : 0 < reg.recursiveCount k
    · simp [hR, hRpos.mp hR]
    · by_cases hE : 0 < reg.exactCount k
      · simp [hR, hE, ← hRpos]
      · simp [hR, hE, ← hRpos]
  · by_cases hR : 0 < reg.recursiveCount k
    · simp only [hR, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hall
      obtain ⟨s, hs⟩ := hRpos.mp hR
      exact absurd hs (hall s)
    · by_cases hE : 0 < reg.exactCount k
      · simp only [hR, hE, ↓reduceIte, true_iff]
        exact ⟨fun s hs => hR (hRpos.mpr ⟨s, hs⟩), hEpos.mp hE⟩
      · simp only [hR, hE, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro _ hex
        exact hE (hEpos.mpr hex)
  · by_cases hR : 0 < reg.recursiveCount k
    · simp only [hR, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hall
      obtain ⟨s, hs⟩ := hRpos.mp hR
      exact absurd hs (hall s)
    · by_cases hE : 0 < reg.exactCount k
      · simp only [hR, hE, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro _ hall
        obtain ⟨s, hs⟩ := hEpos.mp hE
        exact absurd hs (hall s)
      · simp only [hR, hE, ↓reduceIte, true_iff]
        exact ⟨fun s hs => hR (hRpos.mpr ⟨s, hs⟩), fun s hs => hE (hEpos.mpr ⟨s, hs⟩)⟩

/-- Unregister a single `(key, mode)` pair for subscriber `s`, decrementing the corresponding
counter only when present (`main.tex:504-506`). -/
def unregisterOne {Sub K : Type*} [DecidableEq Sub] [DecidableEq K]
    (reg : ObservationRegistry Sub K) (s : Sub) (km : K × ObsMode) :
    ObservationRegistry Sub K :=
  if km ∈ reg.subs s then
    { subscribers := reg.subscribers
      subs := fun s' => if s' = s then (reg.subs s).erase km else reg.subs s'
      exactCount := fun k =>
        if km = (k, .exact) then reg.exactCount k - 1 else reg.exactCount k
      recursiveCount := fun k =>
        if km = (k, .recursive) then reg.recursiveCount k - 1 else reg.recursiveCount k }
  else
    reg

/-- `unregisterOne` preserves `CountConsistent`. -/
theorem CountConsistent.unregisterOne {Sub K : Type*} [DecidableEq Sub] [DecidableEq K]
    {reg : ObservationRegistry Sub K} (hc : reg.CountConsistent) (s : Sub) (km : K × ObsMode) :
    (reg.unregisterOne s km).CountConsistent := by
  unfold ObservationRegistry.unregisterOne
  by_cases hmem : km ∈ reg.subs s
  · rw [ite_eq_left hmem]
    obtain ⟨hdom, heC, hrC⟩ := hc
    have hs_in : s ∈ reg.subscribers := by
      by_contra hns
      rw [hdom s hns] at hmem
      simp at hmem
    refine ⟨?_, ?_, ?_⟩
    · intro s' hs'
      dsimp only at hs' ⊢
      have hne : s' ≠ s := fun hEq => hs' (hEq ▸ hs_in)
      rw [ite_eq_right hne]
      exact hdom s' hs'
    · intro k
      dsimp only
      by_cases hkm : km = (k, .exact)
      · rw [ite_eq_left hkm, heC k]
        have hfilt : reg.subscribers.filter (fun s' =>
            (k, .exact) ∈ (if s' = s then (reg.subs s).erase km else reg.subs s')) =
            (reg.subscribers.filter fun s' => (k, .exact) ∈ reg.subs s').erase s := by
          ext s'
          simp only [Finset.mem_filter, Finset.mem_erase]
          by_cases hs' : s' = s
          · subst hs'; simp [hkm]
          · simp [hs']
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hs_in, hkm ▸ hmem⟩)]
      · rw [ite_eq_right hkm, heC k]
        congr 1
        ext s'
        simp only [Finset.mem_filter]
        by_cases hs' : s' = s
        · subst hs'
          have hne : (k, .exact) ≠ km := Ne.symm hkm
          simp [hne]
        · simp [hs']
    · intro k
      dsimp only
      by_cases hkm : km = (k, .recursive)
      · rw [ite_eq_left hkm, hrC k]
        have hfilt : reg.subscribers.filter (fun s' =>
            (k, .recursive) ∈ (if s' = s then (reg.subs s).erase km else reg.subs s')) =
            (reg.subscribers.filter fun s' => (k, .recursive) ∈ reg.subs s').erase s := by
          ext s'
          simp only [Finset.mem_filter, Finset.mem_erase]
          by_cases hs' : s' = s
          · subst hs'; simp [hkm]
          · simp [hs']
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hs_in, hkm ▸ hmem⟩)]
      · rw [ite_eq_right hkm, hrC k]
        congr 1
        ext s'
        simp only [Finset.mem_filter]
        by_cases hs' : s' = s
        · subst hs'
          have hne : (k, .recursive) ≠ km := Ne.symm hkm
          simp [hne]
        · simp [hs']
  · rw [ite_eq_right hmem]; exact hc

/-- Separator-namespace key matching (`main.tex:678-681`): for path-segment keys `List Seg`,
exact mode matches `changed = registered`, while recursive mode matches `registered <+: changed`. -/
def matchesPathKey {Seg : Type*} [DecidableEq Seg] (mode : ObsMode)
    (registered changed : List Seg) : Bool :=
  match mode with
  | .exact => decide (registered = changed)
  | .recursive => decide (registered <+: changed)

/-- Notification projection (`main.tex:678-684`): the subscribers matching a changed path key
`changed`. -/
def projectNotifications {Sub Seg : Type*} [DecidableEq Seg]
    (reg : ObservationRegistry Sub (List Seg)) (changed : List Seg) : Finset Sub :=
  reg.subscribers.filter fun s =>
    ∃ p ∈ reg.subs s, matchesPathKey p.2 p.1 changed = true

/-- Exact mode matches a changed path iff it equals the registered path. -/
theorem matchesPathKey_exact {Seg : Type*} [DecidableEq Seg] (registered changed : List Seg) :
    matchesPathKey .exact registered changed = decide (registered = changed) := by rfl

/-- Recursive mode matches a changed path iff the registered path is a prefix of it. -/
theorem matchesPathKey_recursive {Seg : Type*} [DecidableEq Seg] (registered changed : List Seg) :
    matchesPathKey .recursive registered changed = decide (registered <+: changed) := by rfl

/-- Membership in `projectNotifications` under `CountConsistent`. -/
theorem CountConsistent.mem_projectNotifications_iff {Sub Seg : Type*}
    [DecidableEq Seg] {reg : ObservationRegistry Sub (List Seg)} (hc : reg.CountConsistent)
    {changed : List Seg} {s : Sub} :
    s ∈ reg.projectNotifications changed ↔
      ∃ p ∈ reg.subs s, matchesPathKey p.2 p.1 changed = true := by
  simp only [projectNotifications, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨p, hp, _⟩
  by_contra hns
  rw [hc.1 s hns] at hp
  simp at hp

end ObservationRegistry

/-! ### Delta overlays (§3.9, §4.5: Lemma 4.3) -/

/-- Exact delta overlay maintaining baseline, current, and move-origin maps together with a
validity flag (§3.9, §4.5, `main.tex:509-527`, `686-711`). -/
@[ext]
structure DeltaOverlay (K V : Type*) where
  /-- Baseline values recorded on first touch of each modified key. -/
  baseline : K → Option V
  /-- Current values of touched keys. -/
  current : K → Option V
  /-- Origin keys recorded for moved current keys. -/
  origin : K → Option K
  /-- Whether all operations applied so far were exact (not invalidated). -/
  valid : Bool

/-- Operations supported by a `DeltaOverlay` (§3.9, §4.5). -/
inductive OverlayOp (K V : Type*) where
  /-- Add a new key `k` with value `v`. -/
  | add (k : K) (v : V)
  /-- Update an existing key `k` from `oldVal` to `newVal`. -/
  | update (k : K) (oldVal newVal : V)
  /-- Delete an existing key `k` with previous value `oldVal`. -/
  | delete (k : K) (oldVal : V)
  /-- Move `src` (with value `oldSrcVal`) to `dst` (with optional previous value `oldDstOpt`)
  and set `dst` to `newDstVal`. -/
  | moveUpdate (src dst : K) (oldSrcVal : V) (oldDstOpt : Option V) (newDstVal : V)
  /-- An inexact operation that invalidates the overlay. -/
  | inexact

namespace DeltaOverlay

/-- Empty valid delta overlay. -/
def empty {K V : Type*} : DeltaOverlay K V where
  baseline := fun _ => none
  current := fun _ => none
  origin := fun _ => none
  valid := true

/-- Ground-truth exact key-value store transition relation for a single `OverlayOp`. -/
def ExactStoreStep {K V : Type*} [DecidableEq K] :
    OverlayOp K V → (K → Option V) → (K → Option V) → Prop
  | .add k v, M, M' =>
      M k = none ∧ M' = Function.update M k (some v)
  | .update k oldV newV, M, M' =>
      M k = some oldV ∧ M' = Function.update M k (some newV)
  | .delete k oldV, M, M' =>
      M k = some oldV ∧ M' = Function.update M k none
  | .moveUpdate src dst oldSrc oldDst newDst, M, M' =>
      M src = some oldSrc ∧ M dst = oldDst ∧
      M' = Function.update (Function.update M src none) dst (some newDst)
  | .inexact, _, _ => False

/-- Multi-step exact ground-truth store execution along a sequence of operations. -/
inductive ExactStoreRun {K V : Type*} [DecidableEq K] :
    List (OverlayOp K V) → (K → Option V) → (K → Option V) → Prop where
  /-- Empty operation list leaves the store unchanged. -/
  | nil (M : K → Option V) : ExactStoreRun [] M M
  /-- Cons an exact operation step onto an exact run. -/
  | cons {op : OverlayOp K V} {ops : List (OverlayOp K V)} {M M₁ M₂ : K → Option V} :
      ExactStoreStep op M M₁ → ExactStoreRun ops M₁ M₂ → ExactStoreRun (op :: ops) M M₂

/-- Helper: apply `add k v` to a delta overlay. -/
def applyAdd {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V) (k : K) (v : V) :
    DeltaOverlay K V :=
  { ov with current := Function.update ov.current k (some v) }

/-- Helper: apply `update k oldV newV` to a delta overlay (`main.tex:688-690`). -/
def applyUpdate {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V) (k : K) (oldV newV : V) :
    DeltaOverlay K V :=
  let baseline' :=
    if (ov.baseline k).isNone ∧ (ov.current k).isNone then
      Function.update ov.baseline k (some oldV)
    else
      ov.baseline
  { ov with
    baseline := baseline'
    current := Function.update ov.current k (some newV) }

/-- Helper: apply `delete k oldV` to a delta overlay (`main.tex:690-692`). -/
def applyDelete {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V) (k : K) (oldV : V) :
    DeltaOverlay K V :=
  let baseline' :=
    if (ov.current k).isNone then
      Function.update ov.baseline k (some oldV)
    else
      ov.baseline
  { ov with
    baseline := baseline'
    current := Function.update ov.current k none
    origin := Function.update ov.origin k none }

/-- Apply one `OverlayOp` to a `DeltaOverlay` (§4.5, `main.tex:688-695`). -/
def applyOp {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V) :
    OverlayOp K V → DeltaOverlay K V
  | .add k v => ov.applyAdd k v
  | .update k oldV newV => ov.applyUpdate k oldV newV
  | .delete k oldV => ov.applyDelete k oldV
  | .moveUpdate src dst oldSrc oldDst newDst =>
    if src = dst then
      ov.applyUpdate src oldSrc newDst
    else
      let origKey := (ov.origin src).getD src
      let ov₁ := ov.applyDelete src oldSrc
      let ov₂ := match oldDst with
        | none => ov₁.applyAdd dst newDst
        | some v₀ => ov₁.applyUpdate dst v₀ newDst
      { ov₂ with origin := Function.update ov₂.origin dst (some origKey) }
  | .inexact => { ov with valid := false }

/-- Apply a sequence of operations to a `DeltaOverlay`. -/
def applyOps {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V)
    (ops : List (OverlayOp K V)) : DeltaOverlay K V :=
  ops.foldl applyOp ov

/-- Applying an empty operation list leaves the overlay unchanged. -/
theorem applyOps_nil {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V) :
    ov.applyOps [] = ov := by rfl

/-- Applying `op :: ops` applies `op` followed by `ops`. -/
theorem applyOps_cons {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V)
    (op : OverlayOp K V) (ops : List (OverlayOp K V)) :
    ov.applyOps (op :: ops) = (ov.applyOp op).applyOps ops := by rfl

/-- Baseline of `DeltaOverlay.empty` is everywhere `none`. -/
theorem empty_baseline {K V : Type*} (k : K) :
    (empty (K := K) (V := V)).baseline k = none := by rfl

/-- Current map of `DeltaOverlay.empty` is everywhere `none`. -/
theorem empty_current {K V : Type*} (k : K) :
    (empty (K := K) (V := V)).current k = none := by rfl

/-- Origin map of `DeltaOverlay.empty` is everywhere `none`. -/
theorem empty_origin {K V : Type*} (k : K) :
    (empty (K := K) (V := V)).origin k = none := by rfl

/-- Exact transition characterization for `OverlayOp.update`. -/
theorem exactStoreStep_update {K V : Type*} [DecidableEq K] {M M' : K → Option V}
    {k : K} {oldV newV : V} :
    ExactStoreStep (.update k oldV newV) M M' ↔
      M k = some oldV ∧ M' = Function.update M k (some newV) := by rfl

/-- Exact transition characterization for `OverlayOp.moveUpdate`. -/
theorem exactStoreStep_moveUpdate {K V : Type*} [DecidableEq K] {M M' : K → Option V}
    {src dst : K} {oldSrc newDst : V} {oldDst : Option V} :
    ExactStoreStep (.moveUpdate src dst oldSrc oldDst newDst) M M' ↔
      M src = some oldSrc ∧ M dst = oldDst ∧
      M' = Function.update (Function.update M src none) dst (some newDst) := by rfl

/-- Origin recorded at `dst` after `moveUpdate src dst` when `src ≠ dst`. -/
theorem applyOp_moveUpdate_origin_self {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V)
    {src dst : K} (hne : src ≠ dst) (oldSrc newDst : V) (oldDst : Option V) :
    (ov.applyOp (.moveUpdate src dst oldSrc oldDst newDst)).origin dst =
      some ((ov.origin src).getD src) := by
  simp [applyOp, hne]

/-- Origin map is preserved by `OverlayOp.update`. -/
theorem applyOp_update_origin {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V)
    (k : K) (oldV newV : V) :
    (ov.applyOp (.update k oldV newV)).origin = ov.origin := by rfl

/-- Current value at `k` after `OverlayOp.update k oldV newV`. -/
theorem applyOp_update_current_self {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V)
    (k : K) (oldV newV : V) :
    (ov.applyOp (.update k oldV newV)).current k = some newV := by
  simp [applyOp, applyUpdate]

/-- Baseline at `k` after `OverlayOp.update k oldV newV` on an untouched key. -/
theorem applyOp_update_baseline_of_none {K V : Type*} [DecidableEq K] {ov : DeltaOverlay K V}
    {k : K} (hb : ov.baseline k = none) (hc : ov.current k = none) (oldV newV : V) :
    (ov.applyOp (.update k oldV newV)).baseline k = some oldV := by
  simp [applyOp, applyUpdate, hb, hc]

/-- Baseline at `src` is preserved by `moveUpdate src dst` (`src ≠ dst`) when already touched. -/
theorem applyOp_moveUpdate_baseline_src_of_isSome {K V : Type*} [DecidableEq K]
    {ov : DeltaOverlay K V} {src dst : K} (hne : src ≠ dst)
    (hc : (ov.current src).isSome) (oldSrc newDst : V) (oldDst : Option V) :
    (ov.applyOp (.moveUpdate src dst oldSrc oldDst newDst)).baseline src = ov.baseline src := by
  have hnc : (ov.current src).isNone = false := by
    cases h : ov.current src <;> simp [h] at hc ⊢
  cases oldDst with
  | none => simp [applyOp, applyDelete, applyAdd, hne, hnc]
  | some v₀ =>
    simp only [applyOp, applyDelete, applyUpdate, hne, hnc, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [Function.update_of_ne hne]

/-- Current value at `src` becomes `none` after `moveUpdate src dst` (`src ≠ dst`). -/
theorem applyOp_moveUpdate_current_src {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V)
    {src dst : K} (hne : src ≠ dst) (oldSrc newDst : V) (oldDst : Option V) :
    (ov.applyOp (.moveUpdate src dst oldSrc oldDst newDst)).current src = none := by
  cases oldDst <;> simp [applyOp, applyDelete, applyAdd, applyUpdate, hne]

/-- Current value at `dst` becomes `some newDst` after `moveUpdate src dst` (`src ≠ dst`). -/
theorem applyOp_moveUpdate_current_dst {K V : Type*} [DecidableEq K] (ov : DeltaOverlay K V)
    {src dst : K} (hne : src ≠ dst) (oldSrc newDst : V) (oldDst : Option V) :
    (ov.applyOp (.moveUpdate src dst oldSrc oldDst newDst)).current dst = some newDst := by
  cases oldDst <;> simp [applyOp, applyDelete, applyAdd, applyUpdate, hne]

/-- Set of changed keys reported by a valid `DeltaOverlay` (`main.tex:707-710`):
keys whose optional baseline value differs from their optional current value. -/
def changedKeys {K V : Type*} (ov : DeltaOverlay K V) : Set K :=
  {k | ov.valid = true ∧ ov.baseline k ≠ ov.current k}

/-- Set of rename pairs `(src, dst)` reported by a valid `DeltaOverlay` (`main.tex:693-695`):
origin `src` exists in baseline, `dst` exists in current, and `src` no longer exists in current. -/
def reportedRenames {K V : Type*} (ov : DeltaOverlay K V) : Set (K × K) :=
  {p | ov.valid = true ∧ ov.origin p.2 = some p.1 ∧
    (ov.baseline p.1).isSome ∧ (ov.current p.2).isSome ∧ (ov.current p.1).isNone}

/-- Membership characterization of `reportedRenames`. -/
theorem mem_reportedRenames_iff {K V : Type*} {ov : DeltaOverlay K V} {p : K × K} :
    p ∈ ov.reportedRenames ↔
      ov.valid = true ∧ ov.origin p.2 = some p.1 ∧
      (ov.baseline p.1).isSome ∧ (ov.current p.2).isSome ∧ (ov.current p.1).isNone := by rfl

/-- Symmetric difference between the domains of two key-value maps, union keys present in both
maps whose values differ (`main.tex:699-701`). -/
def mapDiffKeys {K V : Type*} (M₀ M : K → Option V) : Set K :=
  symmDiff {k | (M₀ k).isSome} {k | (M k).isSome} ∪
    {k | ∃ v₀ v, M₀ k = some v₀ ∧ M k = some v ∧ v₀ ≠ v}

/-- `M₀ k ≠ M k` is equivalent to `k ∈ mapDiffKeys M₀ M` (symmetric difference of domains plus
value-changed keys). -/
theorem ne_iff_mem_mapDiffKeys {K V : Type*} (M₀ M : K → Option V) (k : K) :
    M₀ k ≠ M k ↔ k ∈ mapDiffKeys M₀ M := by
  unfold mapDiffKeys
  simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_ofPred_eq]
  cases h₀ : M₀ k <;> cases h₁ : M k <;> simp

/-- Exact tracking invariant coupling a `DeltaOverlay` to initial store `M₀` and current store
`M`. -/
def TracksStore {K V : Type*} (M₀ M : K → Option V) (ov : DeltaOverlay K V) : Prop :=
  ov.valid = true ∧
  ∀ k, if (ov.baseline k).isSome ∨ (ov.current k).isSome then
    ov.baseline k = M₀ k ∧ ov.current k = M k
  else
    M₀ k = M k

/-- `empty` tracks `(M₀, M₀)` for any initial store `M₀`. -/
theorem tracksStore_empty {K V : Type*} (M₀ : K → Option V) :
    (empty (K := K) (V := V)).TracksStore M₀ M₀ := by
  refine ⟨rfl, fun k => ?_⟩
  simp [empty]

private theorem tracksStore_applyAdd {K V : Type*} [DecidableEq K]
    {M₀ M : K → Option V} {ov : DeltaOverlay K V} (ht : ov.TracksStore M₀ M)
    {k : K} {v : V} (hnone : M k = none) :
    (ov.applyAdd k v).TracksStore M₀ (Function.update M k (some v)) := by
  refine ⟨ht.1, fun x => ?_⟩
  have hx := ht.2 x
  by_cases hxk : x = k
  · subst hxk
    simp only [applyAdd, Function.update_self, Option.isSome_some, or_true, ↓reduceIte, and_true]
    by_cases htouch : (ov.baseline x).isSome ∨ (ov.current x).isSome
    · rw [ite_eq_left htouch] at hx
      exact hx.1
    · rw [ite_eq_right htouch] at hx
      push Not at htouch
      have hb : ov.baseline x = none := Option.not_isSome_iff_eq_none.mp htouch.1
      rw [hb, hx, hnone]
  · simp only [applyAdd, Function.update_of_ne hxk]
    exact hx

private theorem tracksStore_applyUpdate {K V : Type*} [DecidableEq K]
    {M₀ M : K → Option V} {ov : DeltaOverlay K V} (ht : ov.TracksStore M₀ M)
    {k : K} {oldV newV : V} (hsome : M k = some oldV) :
    (ov.applyUpdate k oldV newV).TracksStore M₀ (Function.update M k (some newV)) := by
  refine ⟨ht.1, fun x => ?_⟩
  have hx := ht.2 x
  by_cases hxk : x = k
  · subst hxk
    simp only [applyUpdate, Function.update_self, Option.isSome_some, or_true, ↓reduceIte, and_true]
    by_cases htouch : (ov.baseline x).isSome ∨ (ov.current x).isSome
    · rw [ite_eq_left htouch] at hx
      have hnot : ¬ ((ov.baseline x).isNone ∧ (ov.current x).isNone) := by
        cases h₁ : ov.baseline x <;> cases h₂ : ov.current x <;> simp_all
      rw [ite_eq_right hnot]
      exact hx.1
    · rw [ite_eq_right htouch] at hx
      push Not at htouch
      have hboth : (ov.baseline x).isNone ∧ (ov.current x).isNone :=
        ⟨Option.isNone_iff_eq_none.mpr (Option.not_isSome_iff_eq_none.mp htouch.1),
         Option.isNone_iff_eq_none.mpr (Option.not_isSome_iff_eq_none.mp htouch.2)⟩
      rw [ite_eq_left hboth, Function.update_self, hx, hsome]
  · have hb : (ov.applyUpdate k oldV newV).baseline x = ov.baseline x := by
      dsimp only [applyUpdate]
      split_ifs <;> simp [Function.update_of_ne hxk]
    have hc : (ov.applyUpdate k oldV newV).current x = ov.current x := by
      dsimp only [applyUpdate]
      exact Function.update_of_ne hxk _ _
    by_cases htouch : (ov.baseline x).isSome ∨ (ov.current x).isSome
    · rw [ite_eq_left htouch] at hx
      rw [ite_eq_left (by rwa [hb, hc]), hb, hc, Function.update_of_ne hxk]
      exact hx
    · rw [ite_eq_right htouch] at hx
      rw [ite_eq_right (by rwa [hb, hc]), Function.update_of_ne hxk]
      exact hx

private theorem tracksStore_applyDelete {K V : Type*} [DecidableEq K]
    {M₀ M : K → Option V} {ov : DeltaOverlay K V} (ht : ov.TracksStore M₀ M)
    {k : K} {oldV : V} (hsome : M k = some oldV) :
    (ov.applyDelete k oldV).TracksStore M₀ (Function.update M k none) := by
  refine ⟨ht.1, fun x => ?_⟩
  have hx := ht.2 x
  by_cases hxk : x = k
  · subst hxk
    simp only [applyDelete, Function.update_self, Option.isSome_none]
    by_cases hc_none : (ov.current x).isNone
    · have hc_eq : ov.current x = none := Option.isNone_iff_eq_none.mp hc_none
      have hb_not : ¬ (ov.baseline x).isSome := by
        intro hbs
        have htouch : (ov.baseline x).isSome ∨ (ov.current x).isSome := Or.inl hbs
        rw [ite_eq_left htouch] at hx
        have := hx.2
        rw [hc_eq, hsome] at this
        simp at this
      have hntouch : ¬ ((ov.baseline x).isSome ∨ (ov.current x).isSome) := by
        simp [hb_not, hc_eq]
      rw [ite_eq_right hntouch] at hx
      rw [ite_eq_left hc_none, Function.update_self]
      simp [hx, hsome]
    · rw [ite_eq_right hc_none]
      have hcs : (ov.current x).isSome := by
        cases h : ov.current x <;> simp [h] at hc_none ⊢
      rw [ite_eq_left (Or.inr hcs)] at hx
      by_cases hbs : (ov.baseline x).isSome
      · rw [ite_eq_left (Or.inl hbs)]
        exact ⟨hx.1, trivial⟩
      · have hb_none : ov.baseline x = none := Option.not_isSome_iff_eq_none.mp hbs
        have hnt : ¬ ((ov.baseline x).isSome = true ∨ false = true) := by simp [hbs]
        rw [ite_eq_right hnt, ← hx.1, hb_none]
  · have hb : (ov.applyDelete k oldV).baseline x = ov.baseline x := by
      dsimp only [applyDelete]
      split_ifs <;> simp [Function.update_of_ne hxk]
    have hc : (ov.applyDelete k oldV).current x = ov.current x := by
      dsimp only [applyDelete]
      exact Function.update_of_ne hxk _ _
    by_cases htouch : (ov.baseline x).isSome ∨ (ov.current x).isSome
    · rw [ite_eq_left htouch] at hx
      rw [ite_eq_left (by rwa [hb, hc]), hb, hc, Function.update_of_ne hxk]
      exact hx
    · rw [ite_eq_right htouch] at hx
      rw [ite_eq_right (by rwa [hb, hc]), Function.update_of_ne hxk]
      exact hx

/-- Every exact single operation preserves `TracksStore`. -/
theorem TracksStore.applyOp {K V : Type*} [DecidableEq K]
    {M₀ M M' : K → Option V} {ov : DeltaOverlay K V} {op : OverlayOp K V}
    (ht : ov.TracksStore M₀ M) (hstep : ExactStoreStep op M M') :
    (ov.applyOp op).TracksStore M₀ M' := by
  cases op with
  | add k v =>
    obtain ⟨hnone, rfl⟩ := hstep
    exact tracksStore_applyAdd ht hnone
  | update k oldV newV =>
    obtain ⟨hsome, rfl⟩ := hstep
    exact tracksStore_applyUpdate ht hsome
  | delete k oldV =>
    obtain ⟨hsome, rfl⟩ := hstep
    exact tracksStore_applyDelete ht hsome
  | moveUpdate src dst oldSrc oldDst newDst =>
    obtain ⟨hsrc, hdst, rfl⟩ := hstep
    dsimp only [DeltaOverlay.applyOp]
    by_cases hsd : src = dst
    · subst hsd
      rw [ite_eq_left rfl]
      have hupd : Function.update (Function.update M src none) src (some newDst) =
          Function.update M src (some newDst) := Function.update_idem _ _ _
      rw [hupd]
      exact tracksStore_applyUpdate ht hsrc
    · rw [ite_eq_right hsd]
      have ht₁ := tracksStore_applyDelete ht hsrc
      have hdst₁ : Function.update M src none dst = oldDst := by
        rw [Function.update_of_ne (Ne.symm hsd), hdst]
      cases oldDst with
      | none =>
        exact tracksStore_applyAdd (v := newDst) ht₁ hdst₁
      | some v₀ =>
        exact tracksStore_applyUpdate (newV := newDst) ht₁ hdst₁
  | inexact =>
    exact False.elim hstep

/-- Every sequence of exact operations starting from `(M₀, empty)` preserves `TracksStore`. -/
theorem tracksStore_applyOps {K V : Type*} [DecidableEq K]
    {ops : List (OverlayOp K V)} {M₀ M M' : K → Option V} {ov : DeltaOverlay K V}
    (ht : ov.TracksStore M₀ M) (hrun : ExactStoreRun ops M M') :
    (ov.applyOps ops).TracksStore M₀ M' := by
  induction hrun generalizing ov with
  | nil _ => exact ht
  | cons hstep _ ih => exact ih (ht.applyOp hstep)

/-- **Lemma 4.3 (Overlay exactness, `main.tex:697-711`)**:
if all overlay operations applied from initial store `M₀` to current store `M` are exact (so the
overlay is not invalidated), then the set of changed keys reported by the overlay equals:
1. the exact symmetric difference between the domains of `M₀` and `M`, plus keys whose values
   differ between `M₀` and `M` (`mapDiffKeys M₀ M`); and
2. equivalently, `mapDiffKeys ov.baseline ov.current`. -/
theorem overlay_exactness {K V : Type*} [DecidableEq K]
    (M₀ M : K → Option V) (ops : List (OverlayOp K V))
    (hrun : ExactStoreRun ops M₀ M) :
    let ov := (empty (K := K) (V := V)).applyOps ops
    ov.valid = true ∧
    ov.changedKeys = mapDiffKeys M₀ M ∧
    ov.changedKeys = mapDiffKeys ov.baseline ov.current := by
  have ht : (empty.applyOps ops).TracksStore M₀ M :=
    tracksStore_applyOps (tracksStore_empty M₀) hrun
  set ov := (empty (K := K) (V := V)).applyOps ops
  refine ⟨ht.1, ?_, ?_⟩
  · ext k
    rw [← ne_iff_mem_mapDiffKeys]
    simp only [changedKeys, Set.mem_ofPred_eq, ht.1, true_and]
    have hk := ht.2 k
    by_cases htouch : (ov.baseline k).isSome ∨ (ov.current k).isSome
    · rw [ite_eq_left htouch] at hk
      rw [hk.1, hk.2]
    · rw [ite_eq_right htouch] at hk
      push Not at htouch
      have hb : ov.baseline k = none := Option.not_isSome_iff_eq_none.mp htouch.1
      have hc : ov.current k = none := Option.not_isSome_iff_eq_none.mp htouch.2
      simp [hb, hc, hk]
  · ext k
    rw [← ne_iff_mem_mapDiffKeys]
    simp only [changedKeys, Set.mem_ofPred_eq, ht.1, true_and]

end DeltaOverlay

end Papers.arxiv_2605_22879
