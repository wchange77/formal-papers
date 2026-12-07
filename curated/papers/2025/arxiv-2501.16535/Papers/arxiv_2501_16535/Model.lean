module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Noah G. Singer,
   Bernardo Subercaseaux, "Latency Guarantees for Caching with Delayed Hits", arXiv:2501.16535,
   https://arxiv.org/abs/2501.16535. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Paging.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Finite-State Machine Model for Caching with Delayed Hits

This module formalizes Section 1.1 (competitive ratio) and Section 2 (the finite-state machine
model, validity, model properties, the `(Z, k)`-DelayedHitsCaching problem, and the optimal and
LRU policies) of Keerthana Gurushankar, Noah G. Singer, and Bernardo Subercaseaux,
*Latency Guarantees for Caching with Delayed Hits* (`arXiv:2501.16535`).

Time steps are 0-indexed (`t : Fin T`, representing `1`-indexed steps `1, ..., T`), and pages are
represented by `Fin n` (representing `[n] = {1, ..., n}`) with initial cache
`initCache k n = {p : Fin n | p.val < k}` (representing `[k]`). For `t : ℕ`, `cache t` denotes the
cache state `S^(t)` immediately after step `t - 1` (with `cache 0 = S^(0) = [k]`), so at step
`t < T`, eviction updates `cache t` to `cache (t + 1)` before request `r t` is checked against
`cache (t + 1)` to produce `status t` and `latency t`.

## Main definitions

* `Papers.arxiv_2501_16535.RequestStatus`: request outcome (`init`, `miss`, `delayedHit`, `hit`).
* `Papers.arxiv_2501_16535.ExecutionTrace`, `exec`: deterministic FSM execution on `(r, e)`.
* `Papers.arxiv_2501_16535.ValidSchedule`: schedule validity characterization (Section 2.2).
* `Papers.arxiv_2501_16535.HistoryWindow`, `windowStep`: bounded-window finite automaton
  representation (Section 2.2).
* `Papers.arxiv_2501_16535.cost`, `optCost`, `optPolicy`, `IsOptimalSchedule`: the
  `(Z, k)`-DelayedHitsCaching problem and optimal offline policy (Section 2.3, `def:dhits`).
* `Papers.arxiv_2501_16535.tLast`, `IsLRUSchedule`, `lruSchedule`, `lruPolicy`: the online
  Least-Recently-Used (LRU) policy (Section 2.3).
* `Papers.arxiv_2501_16535.instanceCompetitiveRatio`, `competitiveRatio`: competitive ratio of a
  caching policy (Section 1.1).

## Main results

* `Papers.arxiv_2501_16535.prop_dhit_to_miss`: Proposition `prop:dhit-to-miss` (`main.tex:298`).
* `Papers.arxiv_2501_16535.prop_cache_size`: Proposition `prop:cache-size` (`main.tex:309`).
* `Papers.arxiv_2501_16535.card_cache_eq`: cache-size invariant `|S^(t)| = k` (`main.tex:317`).
* `Papers.arxiv_2501_16535.stepLatency_eq_paging_stepCost_of_delay_one` and
  `validStep_of_delay_one_no_bypass`: recovery of classical `Cslib.DataStructure.Paging` at `Z = 1`
  (`main.tex:323`).
* `Papers.arxiv_2501_16535.lruSchedule_online`: online causality of the LRU policy
  (`main.tex:357`).
-/

public section

namespace Papers.arxiv_2501_16535

open scoped ENNReal

/-- Status of a request in the delayed-hits finite-state machine: `init` represents the special
initialization symbol `∅`, while `miss`, `delayedHit`, and `hit` are the three runtime outcomes. -/
inductive RequestStatus : Type
  | init
  | miss
  | delayedHit
  | hit
  deriving DecidableEq, Repr

instance : Fintype RequestStatus where
  elems := {.init, .miss, .delayedHit, .hit}
  complete x := by cases x <;> decide

/-- A sequence of `T` page requests drawn from `[n] = Fin n`. -/
abbrev RequestSeq (n T : ℕ) : Type := Fin T → Fin n

/-- An eviction schedule of length `T` over `[n] ∪ {⊥}`, where `none` denotes no eviction (`⊥`)
and `some p` denotes evicting page `p`. -/
abbrev EvictionSchedule (n T : ℕ) : Type := Fin T → Option (Fin n)

/-- A deterministic caching policy over page universe `Fin n`, mapping each request sequence of
length `T` to an eviction schedule of length `T`. -/
abbrev CachingPolicy (n : ℕ) : Type := ∀ T : ℕ, RequestSeq n T → EvictionSchedule n T

/-- The initial cache `S^(0) = [k] ⊆ [n]`, represented as `{p : Fin n | p.val < k}`. -/
def initCache (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n ↦ p.val < k)

@[simp]
theorem mem_initCache {k n : ℕ} {p : Fin n} : p ∈ initCache k n ↔ p.val < k := by
  simp only [initCache, Finset.mem_filter, Finset.mem_univ, true_and]

/-- When `k ≤ n`, the initial cache `[k] ⊆ [n]` has exact cardinality `k`. -/
theorem card_initCache {k n : ℕ} (hk : k ≤ n) : (initCache k n).card = k := by
  have hbij : (initCache k n).card = (Finset.range k).card := by
    refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_range.mpr (mem_initCache.mp hp)
    · intro p₁ _ p₂ _ h
      exact Fin.ext h
    · intro a ha
      have hak : a < k := Finset.mem_range.mp ha
      refine ⟨⟨a, lt_of_lt_of_le hak hk⟩, ?_, rfl⟩
      exact mem_initCache.mpr hak
  rw [hbij, Finset.card_range]

/-- The full trajectory of the delayed-hits finite-state machine: `cache t` is `S^(t)` (with
`cache 0 = S^(0)` and `cache (t + 1)` the cache after the eviction step at `t`), `status t` is
`σ^(t + 1)`, and `latency t` is `ΔL^(t + 1)`. -/
@[ext]
structure ExecutionTrace (n : ℕ) : Type where
  /-- Cache contents `S^(t)` after `t` time steps (`cache 0 = initCache k n`). -/
  cache : ℕ → Finset (Fin n)
  /-- Request status `σ` at 0-indexed step `t`. -/
  status : ℕ → RequestStatus
  /-- Latency `ΔL` incurred by the request at 0-indexed step `t`. -/
  latency : ℕ → ℕ

/-- The set of lookback offsets `i ∈ {1, ..., Z - 1}` (with `i ≤ t`) such that step `t - i` was a
`Miss` for the same page `r t`. -/
def matchingMissIndices (Z : ℕ) {n T : ℕ} (r : RequestSeq n T) (st : ℕ → RequestStatus)
    (t : ℕ) (ht : t < T) : Finset ℕ :=
  (Finset.Ico 1 Z).filter (fun i ↦
    if hi : i ≤ t then st (t - i) = .miss ∧ r ⟨t - i, by omega⟩ = r ⟨t, ht⟩ else False)

theorem mem_matchingMissIndices {Z n T : ℕ} {r : RequestSeq n T} {st : ℕ → RequestStatus}
    {t : ℕ} {ht : t < T} {i : ℕ} :
    i ∈ matchingMissIndices Z r st t ht ↔
      1 ≤ i ∧ i < Z ∧ ∃ hi : i ≤ t,
        st (t - i) = .miss ∧ r ⟨t - i, by omega⟩ = r ⟨t, ht⟩ := by
  simp only [matchingMissIndices, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    split_ifs at h3 with hi
    exact ⟨h1, h2, hi, h3⟩
  · rintro ⟨h1, h2, hi, h3, h4⟩
    exact ⟨⟨h1, h2⟩, by simp only [hi, ↓reduceDIte, h3, h4, and_self]⟩

/-- Cache update produced at step `t < T` from previous cache `sPrev`, past status `st`, request
sequence `r`, and eviction choice `ev`. -/
def nextCacheStep (Z : ℕ) {n T : ℕ} (r : RequestSeq n T) (ev : Option (Fin n))
    (sPrev : Finset (Fin n)) (st : ℕ → RequestStatus) (t : ℕ) (ht : t < T) : Finset (Fin n) :=
  if h : 1 ≤ Z ∧ Z ≤ t then
    if st (t - Z) = .miss then
      match ev with
      | some p => (insert (r ⟨t - Z, by omega⟩) sPrev).erase p
      | none => sPrev
    else sPrev
  else sPrev

/-- Single step advancing an execution trace from step `t` to step `t + 1`, updating `cache`,
`status`, and `latency`. -/
def stepTrace (Z : ℕ) {n T : ℕ} (r : RequestSeq n T) (ev : Option (Fin n))
    (tr : ExecutionTrace n) (t : ℕ) (ht : t < T) : ExecutionTrace n :=
  let sNext := nextCacheStep Z r ev (tr.cache t) tr.status t ht
  let dset := matchingMissIndices Z r tr.status t ht
  let out : RequestStatus × ℕ :=
    if r ⟨t, ht⟩ ∈ sNext then (.hit, 0)
    else if hne : dset.Nonempty then (.delayedHit, Z - dset.min' hne)
    else (.miss, Z)
  { cache := fun s ↦ if s = t + 1 then sNext else tr.cache s
    status := fun s ↦ if s = t then out.1 else tr.status s
    latency := fun s ↦ if s = t then out.2 else tr.latency s }

/-- Prefix execution of the delayed-hits finite-state machine for the first `m` time steps. -/
def traceUpTo (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) :
    ℕ → ExecutionTrace n
  | 0 => ⟨fun _ ↦ initCache k n, fun _ ↦ .init, fun _ ↦ 0⟩
  | m + 1 =>
    let prev := traceUpTo Z k r e m
    if hm : m < T then stepTrace Z r (e ⟨m, hm⟩) prev m hm else prev

/-- Full execution of the delayed-hits finite-state machine on request sequence `r` and schedule
`e` with delay `Z` and cache size `k`. -/
def exec (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) :
    ExecutionTrace n :=
  traceUpTo Z k r e T

section TraceAPI

variable {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}

private theorem traceUpTo_cache_add {m₁ t : ℕ} (ht : t ≤ m₁) :
    ∀ d : ℕ, (traceUpTo Z k r e (m₁ + d)).cache t = (traceUpTo Z k r e m₁).cache t := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    change (traceUpTo Z k r e ((m₁ + d) + 1)).cache t = _
    simp only [traceUpTo]
    split_ifs with hlt
    · simp only [stepTrace]
      have hne : t ≠ m₁ + d + 1 := by omega
      simp only [hne, ↓reduceIte, ih]
    · exact ih

private theorem traceUpTo_cache_of_le {m₁ m₂ t : ℕ} (hm : m₁ ≤ m₂) (ht : t ≤ m₁) :
    (traceUpTo Z k r e m₂).cache t = (traceUpTo Z k r e m₁).cache t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact traceUpTo_cache_add ht d

private theorem traceUpTo_status_add {m₁ t : ℕ} (ht : t < m₁) :
    ∀ d : ℕ, (traceUpTo Z k r e (m₁ + d)).status t = (traceUpTo Z k r e m₁).status t := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    change (traceUpTo Z k r e ((m₁ + d) + 1)).status t = _
    simp only [traceUpTo]
    split_ifs with hlt
    · simp only [stepTrace]
      have hne : t ≠ m₁ + d := by omega
      simp only [hne, ↓reduceIte, ih]
    · exact ih

private theorem traceUpTo_status_of_lt {m₁ m₂ t : ℕ} (hm : m₁ ≤ m₂) (ht : t < m₁) :
    (traceUpTo Z k r e m₂).status t = (traceUpTo Z k r e m₁).status t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact traceUpTo_status_add ht d

private theorem traceUpTo_latency_add {m₁ t : ℕ} (ht : t < m₁) :
    ∀ d : ℕ, (traceUpTo Z k r e (m₁ + d)).latency t = (traceUpTo Z k r e m₁).latency t := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    change (traceUpTo Z k r e ((m₁ + d) + 1)).latency t = _
    simp only [traceUpTo]
    split_ifs with hlt
    · simp only [stepTrace]
      have hne : t ≠ m₁ + d := by omega
      simp only [hne, ↓reduceIte, ih]
    · exact ih

private theorem traceUpTo_latency_of_lt {m₁ m₂ t : ℕ} (hm : m₁ ≤ m₂) (ht : t < m₁) :
    (traceUpTo Z k r e m₂).latency t = (traceUpTo Z k r e m₁).latency t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact traceUpTo_latency_add ht d

private theorem exec_cache_eq_traceUpTo {m t : ℕ} (hm : m ≤ T) (ht : t ≤ m) :
    (exec Z k r e).cache t = (traceUpTo Z k r e m).cache t :=
  traceUpTo_cache_of_le hm ht

private theorem exec_status_eq_traceUpTo {m t : ℕ} (hm : m ≤ T) (ht : t < m) :
    (exec Z k r e).status t = (traceUpTo Z k r e m).status t :=
  traceUpTo_status_of_lt hm ht

private theorem exec_latency_eq_traceUpTo {m t : ℕ} (hm : m ≤ T) (ht : t < m) :
    (exec Z k r e).latency t = (traceUpTo Z k r e m).latency t :=
  traceUpTo_latency_of_lt hm ht

private theorem matchingMissIndices_traceUpTo_eq_exec {t : ℕ} (ht : t < T) :
    matchingMissIndices Z r (traceUpTo Z k r e t).status t ht =
      matchingMissIndices Z r (exec Z k r e).status t ht := by
  ext i
  simp only [mem_matchingMissIndices]
  refine and_congr_right fun hi1 ↦ and_congr_right fun _ ↦ exists_congr fun hit ↦ ?_
  have hlt : t - i < t := by omega
  rw [exec_status_eq_traceUpTo (Nat.le_of_lt ht) hlt]

private theorem nextCacheStep_traceUpTo_eq_exec {t : ℕ} (ht : t < T) :
    nextCacheStep Z r (e ⟨t, ht⟩) ((traceUpTo Z k r e t).cache t)
        (traceUpTo Z k r e t).status t ht =
      nextCacheStep Z r (e ⟨t, ht⟩) ((exec Z k r e).cache t)
        (exec Z k r e).status t ht := by
  unfold nextCacheStep
  rw [← exec_cache_eq_traceUpTo (Nat.le_of_lt ht) (le_refl t)]
  by_cases hZ : 1 ≤ Z ∧ Z ≤ t
  · simp only [hZ]
    rw [← exec_status_eq_traceUpTo (Nat.le_of_lt ht) (by omega : t - Z < t)]
  · simp only [hZ, ↓reduceDIte]

/-- Initial cache condition `S^(0) = [k]`. -/
@[simp]
theorem exec_cache_zero : (exec Z k r e).cache 0 = initCache k n := by
  rw [exec_cache_eq_traceUpTo (Nat.zero_le T) (le_refl 0)]
  rfl

/-- Cache transition equation at time step `t < T`. -/
theorem exec_cache_succ {t : ℕ} (ht : t < T) :
    (exec Z k r e).cache (t + 1) =
      nextCacheStep Z r (e ⟨t, ht⟩) ((exec Z k r e).cache t) (exec Z k r e).status t ht := by
  rw [exec_cache_eq_traceUpTo (Nat.succ_le_of_lt ht) (le_refl (t + 1))]
  simp only [traceUpTo, ht, ↓reduceDIte, stepTrace, ↓reduceIte]
  exact nextCacheStep_traceUpTo_eq_exec ht

/-- Cache transition when an eviction is triggered (`1 ≤ Z`, `Z ≤ t`, `status (t - Z) = .miss`)
and `e t = some ev`. -/
theorem exec_cache_succ_of_miss {t : ℕ} (ht : t < T) (hZ : 1 ≤ Z) (hZt : Z ≤ t)
    (hmiss : (exec Z k r e).status (t - Z) = .miss) {ev : Fin n} (hev : e ⟨t, ht⟩ = some ev) :
    (exec Z k r e).cache (t + 1) =
      (insert (r ⟨t - Z, by omega⟩) ((exec Z k r e).cache t)).erase ev := by
  rw [exec_cache_succ ht]
  unfold nextCacheStep
  simp only [hZ, hZt, and_self, ↓reduceDIte, hmiss, ↓reduceIte, hev]

/-- Cache remains unchanged at step `t` when no eviction is triggered. -/
theorem exec_cache_succ_of_not_miss {t : ℕ} (ht : t < T)
    (hnot : ¬(1 ≤ Z ∧ Z ≤ t ∧ (exec Z k r e).status (t - Z) = .miss)) :
    (exec Z k r e).cache (t + 1) = (exec Z k r e).cache t := by
  rw [exec_cache_succ ht]
  unfold nextCacheStep
  split_ifs with hZ hmiss
  · exact absurd ⟨hZ.1, hZ.2, hmiss⟩ hnot
  · rfl
  · rfl

/-- Request status equation at time step `t < T`. -/
theorem exec_status_eq {t : ℕ} (ht : t < T) :
    (exec Z k r e).status t =
      if r ⟨t, ht⟩ ∈ (exec Z k r e).cache (t + 1) then .hit
      else if (matchingMissIndices Z r (exec Z k r e).status t ht).Nonempty then .delayedHit
      else .miss := by
  rw [exec_status_eq_traceUpTo (Nat.succ_le_of_lt ht) (Nat.lt_succ_self t)]
  simp only [traceUpTo, ht, ↓reduceDIte, stepTrace, ↓reduceIte]
  rw [nextCacheStep_traceUpTo_eq_exec ht, ← exec_cache_succ ht,
    matchingMissIndices_traceUpTo_eq_exec ht]
  split_ifs <;> rfl

/-- Step latency equation at time step `t < T`. -/
theorem exec_latency_eq {t : ℕ} (ht : t < T) :
    (exec Z k r e).latency t =
      if r ⟨t, ht⟩ ∈ (exec Z k r e).cache (t + 1) then 0
      else if hne : (matchingMissIndices Z r (exec Z k r e).status t ht).Nonempty then
        Z - (matchingMissIndices Z r (exec Z k r e).status t ht).min' hne
      else Z := by
  rw [exec_latency_eq_traceUpTo (Nat.succ_le_of_lt ht) (Nat.lt_succ_self t)]
  simp only [traceUpTo, ht, ↓reduceDIte, stepTrace, ↓reduceIte]
  rw [nextCacheStep_traceUpTo_eq_exec ht, ← exec_cache_succ ht,
    matchingMissIndices_traceUpTo_eq_exec ht]
  split_ifs <;> rfl

/-- At every runtime step `t < T`, the request status is never the initialization symbol `init`. -/
theorem exec_status_ne_init {t : ℕ} (ht : t < T) : (exec Z k r e).status t ≠ .init := by
  rw [exec_status_eq ht]
  split_ifs <;> decide

/-- A step is a `Hit` iff the requested page resides in `cache (t + 1)`. -/
theorem exec_status_eq_hit_iff {t : ℕ} (ht : t < T) :
    (exec Z k r e).status t = .hit ↔ r ⟨t, ht⟩ ∈ (exec Z k r e).cache (t + 1) := by
  rw [exec_status_eq ht]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩

/-- If step `t` is a `Hit`, its incurred latency is `0`. -/
theorem exec_latency_of_hit {t : ℕ} (ht : t < T) (h : (exec Z k r e).status t = .hit) :
    (exec Z k r e).latency t = 0 := by
  have hmem := (exec_status_eq_hit_iff ht).mp h
  rw [exec_latency_eq ht]
  simp only [hmem, ↓reduceIte]

/-- If step `t` is a `Miss`, its requested page is not in `cache (t + 1)`. -/
theorem not_mem_cache_of_miss {t : ℕ} (ht : t < T) (h : (exec Z k r e).status t = .miss) :
    r ⟨t, ht⟩ ∉ (exec Z k r e).cache (t + 1) := by
  intro hmem
  have hhit := (exec_status_eq_hit_iff ht).mpr hmem
  rw [h] at hhit
  exact absurd hhit (by decide)

/-- If step `t` is a `Miss`, its incurred latency is `Z`. -/
theorem exec_latency_of_miss {t : ℕ} (ht : t < T) (h : (exec Z k r e).status t = .miss) :
    (exec Z k r e).latency t = Z := by
  rw [exec_status_eq ht] at h
  rw [exec_latency_eq ht]
  by_cases h1 : r ⟨t, ht⟩ ∈ (exec Z k r e).cache (t + 1)
  · simp only [h1, ↓reduceIte] at h
    exact absurd h (by decide)
  · by_cases h2 : (matchingMissIndices Z r (exec Z k r e).status t ht).Nonempty
    · simp only [h1, h2, ↓reduceIte] at h
      exact absurd h (by decide)
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]

/-- Every step incurs latency at most `Z`. -/
theorem exec_latency_le {t : ℕ} (ht : t < T) : (exec Z k r e).latency t ≤ Z := by
  rw [exec_latency_eq ht]
  split_ifs
  · exact Nat.zero_le Z
  · exact Nat.sub_le Z _
  · exact le_refl Z

/-- If the cache changes at step `t < T`, then an eviction was triggered (`1 ≤ Z`, `Z ≤ t`, and
`status (t - Z) = .miss`). -/
theorem miss_of_cache_ne {t : ℕ} (ht : t < T)
    (hne : (exec Z k r e).cache (t + 1) ≠ (exec Z k r e).cache t) :
    1 ≤ Z ∧ Z ≤ t ∧ (exec Z k r e).status (t - Z) = .miss := by
  by_contra h
  exact hne (exec_cache_succ_of_not_miss ht h)

/-- If a page `p` enters the cache at step `t < T` (`p ∉ cache t`, `p ∈ cache (t + 1)`), then
`1 ≤ Z`, `Z ≤ t`, `status (t - Z) = .miss`, and `r (t - Z) = p`. -/
theorem miss_and_req_of_mem_cache_succ {t : ℕ} (ht : t < T) {p : Fin n}
    (hnot : p ∉ (exec Z k r e).cache t) (hmem : p ∈ (exec Z k r e).cache (t + 1)) :
    ∃ h : 1 ≤ Z ∧ Z ≤ t,
      (exec Z k r e).status (t - Z) = .miss ∧ r ⟨t - Z, by omega⟩ = p := by
  have hne : (exec Z k r e).cache (t + 1) ≠ (exec Z k r e).cache t := by
    intro heq
    rw [heq] at hmem
    exact hnot hmem
  have hmiss := miss_of_cache_ne ht hne
  refine ⟨⟨hmiss.1, hmiss.2.1⟩, hmiss.2.2, ?_⟩
  rw [exec_cache_succ ht] at hmem
  unfold nextCacheStep at hmem
  simp only [hmiss.1, hmiss.2.1, and_self, ↓reduceDIte, hmiss.2.2, ↓reduceIte] at hmem
  cases he : e ⟨t, ht⟩ with
  | none =>
    rw [he] at hmem
    exact absurd hmem hnot
  | some ev =>
    rw [he] at hmem
    have hmem' := Finset.mem_of_mem_erase hmem
    rcases Finset.mem_insert.mp hmem' with rfl | hold
    · rfl
    · exact absurd hold hnot

/-- If a page `p` leaves the cache at step `t < T` (`p ∈ cache t`, `p ∉ cache (t + 1)`), then
`1 ≤ Z`, `Z ≤ t`, `status (t - Z) = .miss`, and `e t = some p`. -/
theorem eviction_of_not_mem_cache_succ {t : ℕ} (ht : t < T) {p : Fin n}
    (hmem : p ∈ (exec Z k r e).cache t) (hnot : p ∉ (exec Z k r e).cache (t + 1)) :
    (1 ≤ Z ∧ Z ≤ t ∧ (exec Z k r e).status (t - Z) = .miss) ∧ e ⟨t, ht⟩ = some p := by
  have hne : (exec Z k r e).cache (t + 1) ≠ (exec Z k r e).cache t := by
    intro heq
    rw [heq] at hnot
    exact hnot hmem
  have hmiss := miss_of_cache_ne ht hne
  refine ⟨hmiss, ?_⟩
  rw [exec_cache_succ ht] at hnot
  unfold nextCacheStep at hnot
  simp only [hmiss.1, hmiss.2.1, and_self, ↓reduceDIte, hmiss.2.2, ↓reduceIte] at hnot
  cases he : e ⟨t, ht⟩ with
  | none =>
    rw [he] at hnot
    exact absurd hmem hnot
  | some ev =>
    rw [he] at hnot
    by_cases hpe : p = ev
    · rw [hpe]
    · exfalso
      apply hnot
      exact Finset.mem_erase.mpr ⟨hpe, Finset.mem_insert_of_mem hmem⟩

/-- Simultaneous key invariant of the delayed-hits FSM: after a `Miss` at step `t`, the missed page
`r t` remains absent from `cache (s + 1)` for all `t ≤ s < t + Z`, and any subsequent request for
`r t` at `t < s < t + Z` is a `DelayedHit`. -/
theorem not_mem_cache_and_delayedHit_after_miss :
    ∀ s : ℕ, s < T →
      (∀ t : ℕ, (ht : t < T) → t ≤ s → s < t + Z → (exec Z k r e).status t = .miss →
        r ⟨t, ht⟩ ∉ (exec Z k r e).cache (s + 1)) ∧
      (∀ t : ℕ, (ht : t < T) → t < s → s < t + Z → (exec Z k r e).status t = .miss →
        ∀ hs : s < T, r ⟨s, hs⟩ = r ⟨t, ht⟩ → (exec Z k r e).status s = .delayedHit) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    have hnotMem :
        ∀ t : ℕ, (ht : t < T) → t ≤ s → s < t + Z → (exec Z k r e).status t = .miss →
          r ⟨t, ht⟩ ∉ (exec Z k r e).cache (s + 1) := by
      intro t ht hts hlt hmiss
      rcases eq_or_lt_of_le hts with rfl | hts_lt
      · exact not_mem_cache_of_miss ht hmiss
      · have hprev : r ⟨t, ht⟩ ∉ (exec Z k r e).cache s := by
          have h1 := (ih (s - 1) (by omega) (by omega)).1 t ht (by omega) (by omega) hmiss
          have heq : s - 1 + 1 = s := by omega
          rwa [heq] at h1
        intro hmem
        obtain ⟨⟨hZ1, hZs⟩, hmissZ, hreqZ⟩ := miss_and_req_of_mem_cache_succ hs hprev hmem
        have ht_dhit : (exec Z k r e).status t = .delayedHit :=
          (ih t hts_lt ht).2 (s - Z) (by omega) (by omega) (by omega) hmissZ ht hreqZ.symm
        rw [hmiss] at ht_dhit
        exact absurd ht_dhit (by decide)
    refine ⟨hnotMem, ?_⟩
    intro t ht hts hlt hmiss hs' hreq
    have hnot : r ⟨s, hs'⟩ ∉ (exec Z k r e).cache (s + 1) := by
      rw [hreq]
      exact hnotMem t ht (Nat.le_of_lt hts) hlt hmiss
    have hdne : (matchingMissIndices Z r (exec Z k r e).status s hs').Nonempty := by
      refine ⟨s - t, mem_matchingMissIndices.mpr ?_⟩
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · have : s - (s - t) = t := by omega
        rwa [this]
      · have heq : (⟨s - (s - t), by omega⟩ : Fin T) = ⟨t, ht⟩ := by
          ext; dsimp; omega
        rw [heq, hreq]
    rw [exec_status_eq hs']
    simp only [hnot, hdne, ↓reduceIte]

/-- **Proposition `prop:dhit-to-miss`** (`main.tex:298-300`): For every time step `t`, there is at
most one index `i ∈ {1, ..., Z - 1}` such that `status (t - i) = .miss` and `r (t - i) = r t`. -/
theorem prop_dhit_to_miss {t : Fin T} {i₁ i₂ : ℕ}
    (h1_lo : 1 ≤ i₁) (h1_hi : i₁ < Z) (h1_le : i₁ ≤ t.val)
    (h1_miss : (exec Z k r e).status (t.val - i₁) = .miss)
    (h1_req : r ⟨t.val - i₁, by omega⟩ = r t)
    (h2_lo : 1 ≤ i₂) (h2_hi : i₂ < Z) (h2_le : i₂ ≤ t.val)
    (h2_miss : (exec Z k r e).status (t.val - i₂) = .miss)
    (h2_req : r ⟨t.val - i₂, by omega⟩ = r t) : i₁ = i₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdhit := (not_mem_cache_and_delayedHit_after_miss
      (Z := Z) (k := k) (r := r) (e := e) (t.val - i₁) (by omega)).2
      (t.val - i₂) (by omega) (by omega) (by omega) h2_miss (by omega) (h1_req.trans h2_req.symm)
    rw [h1_miss] at hdhit
    exact absurd hdhit (by decide)
  · have hdhit := (not_mem_cache_and_delayedHit_after_miss
      (Z := Z) (k := k) (r := r) (e := e) (t.val - i₂) (by omega)).2
      (t.val - i₁) (by omega) (by omega) (by omega) h1_miss (by omega) (h2_req.trans h1_req.symm)
    rw [h2_miss] at hdhit
    exact absurd hdhit (by decide)

/-- Every `DelayedHit` at step `t` has a unique associated `Miss` at `t - i` (`1 ≤ i < Z`). -/
theorem delayedHit_unique_miss {t : Fin T}
    (hd : (exec Z k r e).status t.val = .delayedHit) :
    ∃! i : ℕ, 1 ≤ i ∧ i < Z ∧ ∃ hi : i ≤ t.val,
      (exec Z k r e).status (t.val - i) = .miss ∧ r ⟨t.val - i, by omega⟩ = r t := by
  have hst := exec_status_eq (Z := Z) (k := k) (r := r) (e := e) t.isLt
  rw [hd] at hst
  by_cases h1 : r t ∈ (exec Z k r e).cache (t.val + 1)
  · simp only [h1, ↓reduceIte] at hst
    exact absurd hst (by decide)
  · by_cases h2 : (matchingMissIndices Z r (exec Z k r e).status t.val t.isLt).Nonempty
    · obtain ⟨i₀, hi₀⟩ := h2
      have hm₀ := mem_matchingMissIndices.mp hi₀
      refine ⟨i₀, hm₀, ?_⟩
      intro j hj
      exact prop_dhit_to_miss hj.1 hj.2.1 hj.2.2.choose hj.2.2.choose_spec.1 hj.2.2.choose_spec.2
        hm₀.1 hm₀.2.1 hm₀.2.2.choose hm₀.2.2.choose_spec.1 hm₀.2.2.choose_spec.2
    · simp only [h1, h2, ↓reduceIte] at hst
      exact absurd hst (by decide)

/-- Latency formula for a `DelayedHit`: if `status t = .delayedHit` and `i ∈ {1, ..., Z - 1}` is
its associated miss offset, then `latency t = Z - i`. -/
theorem exec_latency_of_delayedHit {t : Fin T} {i : ℕ}
    (hd : (exec Z k r e).status t.val = .delayedHit)
    (h1 : 1 ≤ i) (h2 : i < Z) (hi : i ≤ t.val)
    (hmiss : (exec Z k r e).status (t.val - i) = .miss)
    (hreq : r ⟨t.val - i, by omega⟩ = r t) :
    (exec Z k r e).latency t.val = Z - i := by
  have hnot : r t ∉ (exec Z k r e).cache (t.val + 1) := by
    intro hmem
    have hhit := (exec_status_eq_hit_iff (Z := Z) (k := k) (r := r) (e := e) t.isLt).mpr hmem
    rw [hd] at hhit
    exact absurd hhit (by decide)
  have himem : i ∈ matchingMissIndices Z r (exec Z k r e).status t.val t.isLt :=
    mem_matchingMissIndices.mpr ⟨h1, h2, hi, hmiss, hreq⟩
  have hne : (matchingMissIndices Z r (exec Z k r e).status t.val t.isLt).Nonempty := ⟨i, himem⟩
  rw [exec_latency_eq t.isLt]
  simp only [hnot, hne, ↓reduceIte, ↓reduceDIte]
  have hmin_mem := mem_matchingMissIndices.mp (Finset.min'_mem _ hne)
  have heq : (matchingMissIndices Z r (exec Z k r e).status t.val t.isLt).min' hne = i :=
    prop_dhit_to_miss hmin_mem.1 hmin_mem.2.1 hmin_mem.2.2.choose
      hmin_mem.2.2.choose_spec.1 hmin_mem.2.2.choose_spec.2 h1 h2 hi hmiss hreq
  rw [heq]

/-- **Proposition `prop:cache-size`** (`main.tex:309-311`): For all `t : Fin T`, if `1 ≤ Z`,
`Z ≤ t.val`, and `status (t - Z) = .miss`, then `r (t - Z) ∉ cache t` (i.e., `r_{t-Z} ∉ S^(t-1)`
in 1-indexed notation). -/
theorem prop_cache_size {t : Fin T} (hZ : 1 ≤ Z) (hZt : Z ≤ t.val)
    (hmiss : (exec Z k r e).status (t.val - Z) = .miss) :
    r ⟨t.val - Z, by omega⟩ ∉ (exec Z k r e).cache t.val := by
  have h1 := (not_mem_cache_and_delayedHit_after_miss
    (Z := Z) (k := k) (r := r) (e := e) (t.val - 1) (by omega)).1
    (t.val - Z) (by omega) (by omega) (by omega) hmiss
  have heq : t.val - 1 + 1 = t.val := by omega
  rwa [heq] at h1

private theorem stepTrace_congr {r₁ r₂ : RequestSeq n T} {ev₁ ev₂ : Option (Fin n)}
    {tr₁ tr₂ : ExecutionTrace n} {m : ℕ} (hm : m < T)
    (htr : tr₁ = tr₂) (hev : ev₁ = ev₂)
    (hr : ∀ u : Fin T, u.val ≤ m → r₁ u = r₂ u) :
    stepTrace Z r₁ ev₁ tr₁ m hm = stepTrace Z r₂ ev₂ tr₂ m hm := by
  subst htr hev
  have hr_m : r₁ ⟨m, hm⟩ = r₂ ⟨m, hm⟩ := hr ⟨m, hm⟩ (le_refl m)
  have hcacheEq :
      nextCacheStep Z r₁ ev₁ (tr₁.cache m) tr₁.status m hm =
        nextCacheStep Z r₂ ev₁ (tr₁.cache m) tr₁.status m hm := by
    unfold nextCacheStep
    split_ifs with hZ hmiss
    · have hrZ : r₁ ⟨m - Z, by omega⟩ = r₂ ⟨m - Z, by omega⟩ :=
        hr ⟨m - Z, by omega⟩ (by change m - Z ≤ m; omega)
      rw [hrZ]
    · rfl
    · rfl
  have hdsetEq :
      matchingMissIndices Z r₁ tr₁.status m hm =
        matchingMissIndices Z r₂ tr₁.status m hm := by
    ext i
    simp only [mem_matchingMissIndices]
    refine and_congr_right fun hi1 ↦ and_congr_right fun _ ↦ exists_congr fun him ↦ ?_
    have hrI : r₁ ⟨m - i, by omega⟩ = r₂ ⟨m - i, by omega⟩ :=
      hr ⟨m - i, by omega⟩ (by change m - i ≤ m; omega)
    rw [hr_m, hrI]
  unfold stepTrace
  simp only [hcacheEq, hdsetEq, hr_m]

/-- Locality/prefix invariance: `traceUpTo` at step `m` depends only on requests and evictions at
indices `< m`. -/
theorem traceUpTo_congr {r₁ r₂ : RequestSeq n T} {e₁ e₂ : EvictionSchedule n T} {m : ℕ}
    (hr : ∀ s : Fin T, s.val < m → r₁ s = r₂ s)
    (he : ∀ s : Fin T, s.val < m → e₁ s = e₂ s) :
    traceUpTo Z k r₁ e₁ m = traceUpTo Z k r₂ e₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (fun s hs ↦ hr s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ he s (Nat.lt_succ_of_lt hs))
    simp only [traceUpTo]
    split_ifs with hm
    · exact stepTrace_congr hm ih' (he ⟨m, hm⟩ (Nat.lt_succ_self m))
        (fun u hu ↦ hr u (Nat.lt_succ_of_le hu))
    · exact ih'

end TraceAPI

/-! ### Schedule Validity and Cache-Size Invariant (Section 2.2) -/

/-- A schedule `e` is valid on request sequence `r` (Section 2.2, `main.tex:289-294`) iff for
every time step `t`:
1. If `e t ≠ none`, then `1 ≤ Z`, `Z ≤ t`, and `status (t - Z) = .miss`;
2. If `1 ≤ Z`, `Z ≤ t`, and `status (t - Z) = .miss`, then `e t = some p` for some
   `p ∈ cache t ∪ {r (t - Z)}`. -/
def ValidSchedule (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) : Prop :=
  ∀ t : Fin T,
    ((e t).isSome → 1 ≤ Z ∧ Z ≤ t.val ∧ (exec Z k r e).status (t.val - Z) = .miss) ∧
    (∀ h : 1 ≤ Z ∧ Z ≤ t.val ∧ (exec Z k r e).status (t.val - Z) = .miss,
      ∃ p : Fin n, e t = some p ∧ p ∈ insert (r ⟨t.val - Z, by omega⟩) ((exec Z k r e).cache t.val))

/-- If a valid schedule evicts at step `t`, then `1 ≤ Z`, `Z ≤ t`, and `status (t - Z) = .miss`. -/
theorem ValidSchedule.miss_of_isSome {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) {t : Fin T} (hs : (e t).isSome) :
    1 ≤ Z ∧ Z ≤ t.val ∧ (exec Z k r e).status (t.val - Z) = .miss :=
  (hv t).1 hs

/-- If a valid schedule experiences a miss `Z` steps before `t`, then `e t = some p` for some
`p ∈ cache t ∪ {r (t - Z)}`. -/
theorem ValidSchedule.evict_of_miss {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) {t : Fin T}
    (h : 1 ≤ Z ∧ Z ≤ t.val ∧ (exec Z k r e).status (t.val - Z) = .miss) :
    ∃ p : Fin n, e t = some p ∧
      p ∈ insert (r ⟨t.val - Z, by omega⟩) ((exec Z k r e).cache t.val) :=
  (hv t).2 h

/-- **Corollary to Proposition `prop:cache-size`** (`main.tex:317`): Along any valid schedule with
`k ≤ n`, the cache maintains exact cardinality `k` at every time step `t ≤ T`. -/
theorem card_cache_eq {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hk : k ≤ n) (hv : ValidSchedule Z k r e) :
    ∀ t : ℕ, t ≤ T → ((exec Z k r e).cache t).card = k := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [exec_cache_zero]
    exact card_initCache hk
  | succ t ih =>
    intro ht
    have hlt : t < T := Nat.lt_of_succ_le ht
    have hprev := ih (Nat.le_of_lt hlt)
    by_cases hmiss : 1 ≤ Z ∧ Z ≤ t ∧ (exec Z k r e).status (t - Z) = .miss
    · obtain ⟨p, hep, hpmem⟩ := hv.evict_of_miss (t := ⟨t, hlt⟩) hmiss
      rw [exec_cache_succ_of_miss hlt hmiss.1 hmiss.2.1 hmiss.2.2 hep]
      have hnot : r ⟨t - Z, by omega⟩ ∉ (exec Z k r e).cache t :=
        prop_cache_size (t := ⟨t, hlt⟩) hmiss.1 hmiss.2.1 hmiss.2.2
      rw [Finset.card_erase_of_mem hpmem, Finset.card_insert_of_notMem hnot, hprev]
      omega
    · rw [exec_cache_succ_of_not_miss hlt hmiss]
      exact hprev

/-- Every cache along a valid schedule satisfies `Cslib.DataStructure.Paging.ValidCache k`. -/
theorem validCache_of_validSchedule {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hk : k ≤ n) (hv : ValidSchedule Z k r e) {t : ℕ} (ht : t ≤ T) :
    Cslib.DataStructure.Paging.ValidCache k ((exec Z k r e).cache t) :=
  (card_cache_eq hk hv t ht).le

/-! ### Special Case `Z = 1` and Bounded-Window Finite Automaton (Section 2.2) -/

/-- When `Z = 1`, no request is ever a `DelayedHit` (`main.tex:323`). -/
theorem status_ne_delayedHit_of_delay_one {k n T : ℕ}
    {r : RequestSeq n T} {e : EvictionSchedule n T} {t : ℕ} (ht : t < T) :
    (exec 1 k r e).status t ≠ .delayedHit := by
  rw [exec_status_eq ht]
  have hempty : matchingMissIndices 1 r (exec 1 k r e).status t ht = ∅ := by
    ext i
    simp only [mem_matchingMissIndices, Finset.notMem_empty, iff_false]
    omega
  rw [hempty]
  split_ifs with h1 h2
  · decide
  · exact absurd h2 Finset.not_nonempty_empty
  · decide

/-- When `Z = 1`, the per-step latency coincides with `Cslib.DataStructure.Paging.stepCost`
(`0` on hit, `1` on miss; `main.tex:323`). -/
theorem stepLatency_eq_paging_stepCost_of_delay_one {k n T : ℕ}
    {r : RequestSeq n T} {e : EvictionSchedule n T} {t : ℕ} (ht : t < T) :
    (exec 1 k r e).latency t =
      Cslib.DataStructure.Paging.stepCost
        ((exec 1 k r e).cache (t + 1)) (r ⟨t, ht⟩) ((exec 1 k r e).cache (t + 1)) := by
  rw [exec_latency_eq ht]
  have hempty : matchingMissIndices 1 r (exec 1 k r e).status t ht = ∅ := by
    ext i
    simp only [mem_matchingMissIndices, Finset.notMem_empty, iff_false]
    omega
  rw [hempty]
  split_ifs with hmem hne
  · rw [Cslib.DataStructure.Paging.stepCost_of_mem hmem]
  · exact absurd hne Finset.not_nonempty_empty
  · rw [Cslib.DataStructure.Paging.stepCost_of_notMem hmem]

/-- When `Z = 1` and step `t + 1` does not bypass the missed page `r t` (`e (t + 1) ≠ some (r t)`),
the transition from `cache (t + 1)` to `cache (t + 2)` is a valid classical demand-paging step
`Cslib.DataStructure.Paging.ValidStep` (`main.tex:323`). -/
theorem validStep_of_delay_one_no_bypass {k n T : ℕ}
    {r : RequestSeq n T} {e : EvictionSchedule n T} (hk : k ≤ n) (hv : ValidSchedule 1 k r e)
    {t : ℕ} (ht1 : t + 1 < T) (hnobypass : e ⟨t + 1, ht1⟩ ≠ some (r ⟨t, by omega⟩)) :
    Cslib.DataStructure.Paging.ValidStep k
      ((exec 1 k r e).cache (t + 1)) (r ⟨t, by omega⟩) ((exec 1 k r e).cache (t + 2)) := by
  have ht : t < T := by omega
  have hc1 := validCache_of_validSchedule hk hv (by omega : t + 1 ≤ T)
  by_cases hmem : r ⟨t, ht⟩ ∈ (exec 1 k r e).cache (t + 1)
  · have hhit : (exec 1 k r e).status t = .hit := (exec_status_eq_hit_iff ht).mpr hmem
    have hnot : ¬(1 ≤ 1 ∧ 1 ≤ t + 1 ∧ (exec 1 k r e).status (t + 1 - 1) = .miss) := by
      simp only [Nat.add_sub_cancel, hhit, reduceCtorEq, and_false, not_false_eq_true]
    rw [exec_cache_succ_of_not_miss ht1 hnot]
    exact Cslib.DataStructure.Paging.validStep_hit hc1 hmem
  · have hmiss : (exec 1 k r e).status t = .miss := by
      have hst := exec_status_eq (Z := 1) (k := k) (r := r) (e := e) ht
      have hempty : matchingMissIndices 1 r (exec 1 k r e).status t ht = ∅ := by
        ext i; simp only [mem_matchingMissIndices, Finset.notMem_empty, iff_false]; omega
      rw [hst, hempty]
      simp only [hmem, Finset.not_nonempty_empty, ↓reduceIte]
    have hcond : 1 ≤ 1 ∧ 1 ≤ t + 1 ∧ (exec 1 k r e).status (t + 1 - 1) = .miss :=
      ⟨le_refl 1, Nat.le_add_left 1 t, by simpa only [Nat.add_sub_cancel] using hmiss⟩
    obtain ⟨ev, hev, hevMem⟩ := hv.evict_of_miss (t := ⟨t + 1, ht1⟩) hcond
    have hreqEq : (⟨t + 1 - 1, by omega⟩ : Fin T) = ⟨t, ht⟩ :=
      Fin.ext (by simp only [Nat.add_sub_cancel])
    have hne : ev ≠ r ⟨t, ht⟩ := fun h ↦ hnobypass (by rw [hev, h])
    have hevCache : ev ∈ (exec 1 k r e).cache (t + 1) := by
      rw [hreqEq] at hevMem
      rcases Finset.mem_insert.mp hevMem with h | h
      · exact absurd h hne
      · exact h
    have hcache : (exec 1 k r e).cache (t + 2) =
        insert (r ⟨t, ht⟩) (((exec 1 k r e).cache (t + 1)).erase ev) := by
      rw [exec_cache_succ_of_miss ht1 hcond.1 hcond.2.1 hcond.2.2 hev, hreqEq,
        Finset.erase_insert_of_ne hne.symm]
    rw [hcache]
    exact Cslib.DataStructure.Paging.validStep_replace hc1 hmem hevCache

/-- Bounded `Z`-step automaton state for fixed delay `Z` and page universe `Fin n`, storing the
current cache and the status and request page of the preceding `Z` steps (Section 2.2,
`main.tex:324-332`). -/
@[ext]
structure HistoryWindow (Z n : ℕ) : Type where
  /-- Current cache `S^(t - 1)`. -/
  cache : Finset (Fin n)
  /-- Statuses `(σ^(t - 1), ..., σ^(t - Z))` indexed by offset `j = i - 1 : Fin Z`. -/
  pastStatus : Fin Z → RequestStatus
  /-- Request pages `(r_{t - 1}, ..., r_{t - Z})` (`none` before time `0`). -/
  pastReq : Fin Z → Option (Fin n)
  deriving DecidableEq

/-- For fixed `Z` and `n`, the delayed-hits automaton has finitely many states (`main.tex:332`). -/
theorem finite_historyWindow (Z n : ℕ) : Finite (HistoryWindow Z n) := by
  have _ : Finite (Finset (Fin n)) := Finite.of_fintype _
  have _ : Finite (Fin Z → RequestStatus) := Finite.of_fintype _
  have _ : Finite (Fin Z → Option (Fin n)) := Finite.of_fintype _
  exact Finite.of_equiv (Finset (Fin n) × (Fin Z → RequestStatus) × (Fin Z → Option (Fin n)))
    { toFun := fun ⟨c, s, q⟩ ↦ ⟨c, s, q⟩
      invFun := fun w ↦ ⟨w.cache, w.pastStatus, w.pastReq⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Initial automaton window before step `0`. -/
def initWindow (Z k n : ℕ) : HistoryWindow Z n where
  cache := initCache k n
  pastStatus := fun _ ↦ .init
  pastReq := fun _ ↦ none

/-- One-step transition of the bounded-window finite automaton on input `(req, ev)` (returning the
updated window, emitted status, and emitted latency). -/
def windowStep {Z n : ℕ} (hZ : 1 ≤ Z) (w : HistoryWindow Z n) (req : Fin n)
    (ev : Option (Fin n)) : HistoryWindow Z n × RequestStatus × ℕ :=
  let lastIdx : Fin Z := ⟨Z - 1, by omega⟩
  let sNext : Finset (Fin n) :=
    match w.pastStatus lastIdx, w.pastReq lastIdx, ev with
    | .miss, some oldReq, some evPage => (insert oldReq w.cache).erase evPage
    | _, _, _ => w.cache
  let dset : Finset ℕ :=
    (Finset.Ico 1 Z).filter (fun i ↦
      if hi : i - 1 < Z then
        w.pastStatus ⟨i - 1, hi⟩ = .miss ∧ w.pastReq ⟨i - 1, hi⟩ = some req
      else False)
  let out : RequestStatus × ℕ :=
    if req ∈ sNext then (.hit, 0)
    else if hne : dset.Nonempty then (.delayedHit, Z - dset.min' hne)
    else (.miss, Z)
  let nextW : HistoryWindow Z n :=
    { cache := sNext
      pastStatus := fun j ↦ if j.val = 0 then out.1 else w.pastStatus ⟨j.val - 1, by omega⟩
      pastReq := fun j ↦ if j.val = 0 then some req else w.pastReq ⟨j.val - 1, by omega⟩ }
  (nextW, out.1, out.2)

/-- Snapshot of the execution trace `tr` immediately before step `m`. -/
def windowAt (Z : ℕ) {n T : ℕ} (r : RequestSeq n T) (tr : ExecutionTrace n) (m : ℕ) :
    HistoryWindow Z n where
  cache := tr.cache m
  pastStatus := fun j ↦ if j.val + 1 ≤ m then tr.status (m - (j.val + 1)) else .init
  pastReq := fun j ↦
    if h : j.val + 1 ≤ m ∧ m - (j.val + 1) < T then some (r ⟨m - (j.val + 1), h.2⟩) else none

/-- The FSM transition at step `t < T` is determined solely by `windowAt Z r (exec Z k r e) t` and
the current input `(r t, e t)` (`main.tex:324-332`). -/
theorem windowStep_exec {Z k n T : ℕ} (hZ : 1 ≤ Z) {r : RequestSeq n T}
    {e : EvictionSchedule n T} {t : ℕ} (ht : t < T) :
    windowStep hZ (windowAt Z r (exec Z k r e) t) (r ⟨t, ht⟩) (e ⟨t, ht⟩) =
      (windowAt Z r (exec Z k r e) (t + 1),
        (exec Z k r e).status t, (exec Z k r e).latency t) := by
  have hsubZ : Z - 1 + 1 = Z := by omega
  have hcacheEq :
      (match (windowAt Z r (exec Z k r e) t).pastStatus ⟨Z - 1, by omega⟩,
          (windowAt Z r (exec Z k r e) t).pastReq ⟨Z - 1, by omega⟩, e ⟨t, ht⟩ with
        | .miss, some oldReq, some evPage =>
          (insert oldReq ((windowAt Z r (exec Z k r e) t).cache)).erase evPage
        | _, _, _ => (windowAt Z r (exec Z k r e) t).cache) =
      (exec Z k r e).cache (t + 1) := by
    rw [exec_cache_succ ht]
    unfold nextCacheStep
    simp only [windowAt, hsubZ]
    by_cases hZt : Z ≤ t
    · have hlt : t - Z < T := by omega
      have hcond : 1 ≤ Z ∧ Z ≤ t := ⟨hZ, hZt⟩
      simp only [hZt, hlt, hcond, and_self, ↓reduceIte, ↓reduceDIte]
      cases hst : (exec Z k r e).status (t - Z) with
      | miss =>
        simp only [↓reduceIte]
        cases e ⟨t, ht⟩ <;> rfl
      | init => simp only [reduceCtorEq, ↓reduceIte]
      | delayedHit => simp only [reduceCtorEq, ↓reduceIte]
      | hit => simp only [reduceCtorEq, ↓reduceIte]
    · have hcond : ¬(1 ≤ Z ∧ Z ≤ t) := fun h ↦ hZt h.2
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      simp only [hZt, false_and, ↓reduceIte, ↓reduceDIte]
  have hdsetEq :
      ((Finset.Ico 1 Z).filter (fun i ↦
        if hi : i - 1 < Z then
          (windowAt Z r (exec Z k r e) t).pastStatus ⟨i - 1, hi⟩ = .miss ∧
          (windowAt Z r (exec Z k r e) t).pastReq ⟨i - 1, hi⟩ = some (r ⟨t, ht⟩)
        else False)) =
      matchingMissIndices Z r (exec Z k r e).status t ht := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, mem_matchingMissIndices, windowAt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hiZ : i - 1 < Z := by omega
      have hi1 : i - 1 + 1 = i := by omega
      simp only [hiZ, hi1, ↓reduceDIte] at h3
      by_cases hit : i ≤ t
      · have hlt : t - i < T := by omega
        simp only [hit, hlt, and_self, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at h3
        exact ⟨h1, h2, hit, h3⟩
      · simp only [hit, ↓reduceIte, reduceCtorEq, false_and] at h3
    · rintro ⟨h1, h2, hit, hmiss, hreq⟩
      have hiZ : i - 1 < Z := by omega
      have hi1 : i - 1 + 1 = i := by omega
      have hlt : t - i < T := by omega
      refine ⟨⟨h1, h2⟩, ?_⟩
      simp only [hiZ, hi1, hit, hlt, and_self, ↓reduceIte, ↓reduceDIte, Option.some.injEq]
      exact ⟨hmiss, hreq⟩
  have hstEq := exec_status_eq (Z := Z) (k := k) (r := r) (e := e) ht
  have hlatEq := exec_latency_eq (Z := Z) (k := k) (r := r) (e := e) ht
  unfold windowStep
  dsimp only
  rw [hcacheEq, hdsetEq]
  have hout1 :
      (if r ⟨t, ht⟩ ∈ (exec Z k r e).cache (t + 1) then (RequestStatus.hit, 0)
       else if hne : (matchingMissIndices Z r (exec Z k r e).status t ht).Nonempty then
         (.delayedHit, Z - (matchingMissIndices Z r (exec Z k r e).status t ht).min' hne)
       else (.miss, Z)).1 = (exec Z k r e).status t := by
    rw [hstEq]; split_ifs <;> rfl
  have hout2 :
      (if r ⟨t, ht⟩ ∈ (exec Z k r e).cache (t + 1) then (RequestStatus.hit, 0)
       else if hne : (matchingMissIndices Z r (exec Z k r e).status t ht).Nonempty then
         (.delayedHit, Z - (matchingMissIndices Z r (exec Z k r e).status t ht).min' hne)
       else (.miss, Z)).2 = (exec Z k r e).latency t := by
    rw [hlatEq]; split_ifs <;> rfl
  rw [hout1, hout2]
  refine Prod.ext ?_ rfl
  refine HistoryWindow.ext rfl (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simp only [windowAt]
    split_ifs with hj0 h1 h2 h3
    · have : t + 1 - (j.val + 1) = t := by omega
      rw [this]
    · omega
    · have : t + 1 - (j.val + 1) = t - (j.val - 1 + 1) := by omega
      rw [this]
    · omega
    · omega
    · rfl
  · simp only [windowAt]
    split_ifs with hj0 h1 h2 h3
    · congr 1; apply congrArg r; exact Fin.ext (by dsimp only; omega)
    · omega
    · congr 1; apply congrArg r; exact Fin.ext (by dsimp only; omega)
    · omega
    · omega
    · rfl

/-! ### Total Latency, Cost, Optimal Policy, and LRU Policy (Section 2.3) -/

/-- Total latency `∑_{t=1}^T ΔL^(t)` incurred by schedule `e` on request sequence `r`. -/
def totalLatency (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) : ℕ :=
  ∑ t : Fin T, (exec Z k r e).latency t.val

/-- Characterization of `totalLatency` as the sum of per-step latencies over `Fin T`. -/
theorem totalLatency_eq_sum (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) :
    totalLatency Z k r e = ∑ t : Fin T, (exec Z k r e).latency t.val := by
  rfl

/-- The `(Z, k)`-DelayedHitsCaching cost `cost(r, e) ∈ ℕ ∪ {∞}` (`def:dhits`, `main.tex:339-341`):
equals `totalLatency Z k r e` if `e` is valid, and `⊤` (`∞`) otherwise. -/
noncomputable def cost (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) : ENat :=
  by classical exact if ValidSchedule Z k r e then (totalLatency Z k r e : ENat) else ⊤

/-- For a valid schedule `e`, `cost Z k r e = totalLatency Z k r e`. -/
theorem cost_of_valid {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) : cost Z k r e = (totalLatency Z k r e : ENat) := by
  classical
  simp only [cost, hv, ↓reduceIte]

/-- For an invalid schedule `e`, `cost Z k r e = ⊤`. -/
theorem cost_of_not_valid {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ¬ValidSchedule Z k r e) : cost Z k r e = ⊤ := by
  classical
  simp only [cost, hv, ↓reduceIte]

/-- The last request time `t_last(r, p, t) = max {t' < t : r_{t'} = p}` in `WithBot ℕ`, or `⊥`
(`-∞`) if page `p` was never requested strictly before `t` (`main.tex:351`). -/
def tLast {n T : ℕ} (r : RequestSeq n T) (p : Fin n) (t : ℕ) : WithBot ℕ :=
  let s := (Finset.univ.filter (fun u : Fin T ↦ u.val < t ∧ r u = p)).image Fin.val
  if h : s.Nonempty then (s.max' h : WithBot ℕ) else ⊥

/-- If page `p` is requested at time `u < t`, then `u ≤ tLast r p t`. -/
theorem le_tLast_of_req {n T : ℕ} {r : RequestSeq n T} {p : Fin n} {t : ℕ} {u : Fin T}
    (hut : u.val < t) (hr : r u = p) : (u.val : WithBot ℕ) ≤ tLast r p t := by
  unfold tLast
  dsimp only
  have hmem : u.val ∈ (Finset.univ.filter (fun s : Fin T ↦ s.val < t ∧ r s = p)).image Fin.val :=
    Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hut, hr⟩, rfl⟩
  have hne : ((Finset.univ.filter (fun s : Fin T ↦ s.val < t ∧ r s = p)).image Fin.val).Nonempty :=
    ⟨u.val, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact WithBot.coe_le_coe.mpr (Finset.le_max' _ _ hmem)

/-- If page `p` is not requested at any time `u` with `a ≤ u < t`, then `tLast r p t < a`. -/
theorem tLast_lt_of_forall_ne {n T : ℕ} {r : RequestSeq n T} {p : Fin n} {a t : ℕ}
    (h : ∀ u : Fin T, a ≤ u.val → u.val < t → r u ≠ p) :
    tLast r p t < (a : WithBot ℕ) := by
  unfold tLast
  dsimp only
  split_ifs with hne
  · refine WithBot.coe_lt_coe.mpr ?_
    refine (Finset.max'_lt_iff _ hne).mpr ?_
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have ⟨_, hut, hru⟩ := Finset.mem_filter.mp hu
    by_contra hge
    exact h u (not_lt.mp hge) hut hru
  · exact WithBot.bot_lt_coe a

/-- Prefix invariance of `tLast`: `tLast r p t` depends only on requests strictly before `t`. -/
theorem tLast_congr {n T : ℕ} {r₁ r₂ : RequestSeq n T} {p : Fin n} {t : ℕ}
    (hr : ∀ u : Fin T, u.val < t → r₁ u = r₂ u) :
    tLast r₁ p t = tLast r₂ p t := by
  have hs :
      Finset.univ.filter (fun u : Fin T ↦ u.val < t ∧ r₁ u = p) =
        Finset.univ.filter (fun u : Fin T ↦ u.val < t ∧ r₂ u = p) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hut ↦ by rw [hr u hut]
  simp only [tLast, hs]

/-- A schedule `e` satisfies the **LRU policy** specification (`main.tex:353-355`) if at every
step `t`: when `status (t - Z) ≠ .miss` (or `t < Z` or `Z = 0`), `e t = none`; otherwise `e t` is
a page `p ∈ cache t ∪ {r (t - Z)}` minimizing `tLast r · t` over `cache t ∪ {r (t - Z)}`. -/
def IsLRUSchedule (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) : Prop :=
  ∀ t : Fin T,
    if h : 1 ≤ Z ∧ Z ≤ t.val ∧ (exec Z k r e).status (t.val - Z) = .miss then
      ∃ p : Fin n, e t = some p ∧
        p ∈ insert (r ⟨t.val - Z, by omega⟩) ((exec Z k r e).cache t.val) ∧
        ∀ s ∈ insert (r ⟨t.val - Z, by omega⟩) ((exec Z k r e).cache t.val),
          tLast r p t.val ≤ tLast r s t.val
    else e t = none

/-- Every LRU schedule is a valid schedule. -/
theorem validSchedule_of_isLRUSchedule {Z k n T : ℕ} {r : RequestSeq n T}
    {e : EvictionSchedule n T} (hlru : IsLRUSchedule Z k r e) :
    ValidSchedule Z k r e := by
  intro t
  have ht := hlru t
  constructor
  · intro hsome
    by_contra hnot
    simp only [hnot, ↓reduceDIte] at ht
    rw [ht] at hsome
    exact Bool.false_ne_true hsome
  · intro hmiss
    simp only [hmiss.1, hmiss.2.1, hmiss.2.2, and_self, ↓reduceDIte] at ht
    obtain ⟨p, hep, hmem, _⟩ := ht
    exact ⟨p, hep, hmem⟩

/-- When an eviction is triggered at step `t`, an LRU schedule evicts a page in
`cache t ∪ {r (t - Z)}` minimizing `tLast r · t`. -/
theorem IsLRUSchedule.evict_min {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hlru : IsLRUSchedule Z k r e) {t : Fin T}
    (h : 1 ≤ Z ∧ Z ≤ t.val ∧ (exec Z k r e).status (t.val - Z) = .miss) :
    ∃ p : Fin n, e t = some p ∧
      p ∈ insert (r ⟨t.val - Z, by omega⟩) ((exec Z k r e).cache t.val) ∧
      ∀ s ∈ insert (r ⟨t.val - Z, by omega⟩) ((exec Z k r e).cache t.val),
        tLast r p t.val ≤ tLast r s t.val := by
  have ht := hlru t
  simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceDIte] at ht
  exact ht

/-- When no eviction is triggered at step `t`, an LRU schedule outputs `none`. -/
theorem IsLRUSchedule.eq_none_of_not_miss {Z k n T : ℕ} {r : RequestSeq n T}
    {e : EvictionSchedule n T} (hlru : IsLRUSchedule Z k r e) {t : Fin T}
    (h : ¬(1 ≤ Z ∧ Z ≤ t.val ∧ (exec Z k r e).status (t.val - Z) = .miss)) :
    e t = none := by
  have ht := hlru t
  simp only [h, ↓reduceDIte] at ht
  exact ht

private def argminFin {n : ℕ} (f : Fin n → WithBot ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) : Fin n :=
  let m := (S.image f).min' (hS.image f)
  (S.filter (fun s ↦ f s = m)).min' (by
    obtain ⟨a, ha, ham⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image f))
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ham⟩⟩)

private theorem argminFin_mem {n : ℕ} (f : Fin n → WithBot ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) : argminFin f S hS ∈ S :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private theorem argminFin_le {n : ℕ} (f : Fin n → WithBot ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) {s : Fin n} (hs : s ∈ S) : f (argminFin f S hS) ≤ f s := by
  have hmem := Finset.mem_filter.mp (Finset.min'_mem
    (S.filter (fun x ↦ f x = (S.image f).min' (hS.image f)))
    (by
      obtain ⟨a, ha, ham⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image f))
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, ham⟩⟩))
  change f (argminFin f S hS) ≤ f s
  have hm : f (argminFin f S hS) = (S.image f).min' (hS.image f) := hmem.2
  rw [hm]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f hs)

private theorem argminFin_congr {n : ℕ} {f₁ f₂ : Fin n → WithBot ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hf : ∀ s ∈ S, f₁ s = f₂ s) :
    argminFin f₁ S hS = argminFin f₂ S hS := by
  have himg : S.image f₁ = S.image f₂ := Finset.image_congr hf
  have hmin : (S.image f₁).min' (hS.image f₁) = (S.image f₂).min' (hS.image f₂) := by
    congr 1
  have hfilt :
      S.filter (fun s ↦ f₁ s = (S.image f₁).min' (hS.image f₁)) =
        S.filter (fun s ↦ f₂ s = (S.image f₂).min' (hS.image f₂)) := by
    ext s
    simp only [Finset.mem_filter]
    refine and_congr_right fun hs ↦ ?_
    rw [hf s hs, hmin]
  unfold argminFin
  dsimp only
  congr 1

private def lruStepChoice (Z : ℕ) {n T : ℕ} (r : RequestSeq n T)
    (tr : ExecutionTrace n) (m : ℕ) (hm : m < T) : Option (Fin n) :=
  if h : 1 ≤ Z ∧ Z ≤ m then
    if tr.status (m - Z) = .miss then
      let cands := insert (r ⟨m - Z, by omega⟩) (tr.cache m)
      some (argminFin (fun s ↦ tLast r s m) cands (Finset.insert_nonempty _ _))
    else none
  else none

private def lruBuild (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    ℕ → ExecutionTrace n × (ℕ → Option (Fin n))
  | 0 => (⟨fun _ ↦ initCache k n, fun _ ↦ .init, fun _ ↦ 0⟩, fun _ ↦ none)
  | m + 1 =>
    let (prevTr, prevE) := lruBuild Z k r m
    if hm : m < T then
      let ev := lruStepChoice Z r prevTr m hm
      let nextE : ℕ → Option (Fin n) := fun s ↦ if s = m then ev else prevE s
      let nextTr := stepTrace Z r ev prevTr m hm
      (nextTr, nextE)
    else (prevTr, prevE)

/-- Canonical deterministic online LRU eviction schedule `e_LRU = P_LRU(r)` (`main.tex:353-355`),
breaking ties among minimizers of `tLast` by smallest page index. -/
def lruSchedule (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) : EvictionSchedule n T :=
  fun t ↦ (lruBuild Z k r T).2 t.val

/-- The canonical online LRU policy `P_LRU` (`main.tex:353-355`). -/
def lruPolicy (Z k n : ℕ) : CachingPolicy n :=
  fun _ r ↦ lruSchedule Z k r

/-- Application equation for `lruPolicy`. -/
@[simp]
theorem lruPolicy_apply (Z k n T : ℕ) (r : RequestSeq n T) :
    lruPolicy Z k n T r = lruSchedule Z k r := by
  rfl

private theorem lruBuild_sched_add {Z k n T : ℕ} {r : RequestSeq n T} {m₁ t : ℕ}
    (ht : t < m₁) :
    ∀ d : ℕ, (lruBuild Z k r (m₁ + d)).2 t = (lruBuild Z k r m₁).2 t := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    change (lruBuild Z k r ((m₁ + d) + 1)).2 t = _
    simp only [lruBuild]
    split_ifs with hlt
    · dsimp only
      have hne : t ≠ m₁ + d := by omega
      simp only [hne, ↓reduceIte, ih]
    · exact ih

private theorem lruBuild_sched_of_lt {Z k n T : ℕ} {r : RequestSeq n T} {m₁ m₂ t : ℕ}
    (hm : m₁ ≤ m₂) (ht : t < m₁) :
    (lruBuild Z k r m₂).2 t = (lruBuild Z k r m₁).2 t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact lruBuild_sched_add ht d

private theorem lruBuild_sched_eq_none_of_ge {Z k n T : ℕ} {r : RequestSeq n T} :
    ∀ (m s : ℕ), m ≤ s → (lruBuild Z k r m).2 s = none := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro s hs
    simp only [lruBuild]
    split_ifs with hm
    · dsimp only
      have hne : s ≠ m := by omega
      simp only [hne, ↓reduceIte]
      exact ih s (by omega)
    · exact ih s (by omega)

private theorem lruBuild_trace_eq_traceUpTo {Z k n T : ℕ} {r : RequestSeq n T} :
    ∀ m : ℕ, m ≤ T →
      (lruBuild Z k r m).1 = traceUpTo Z k r (lruSchedule Z k r) m := by
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro hm
    have hlt : m < T := Nat.lt_of_succ_le hm
    have ih' := ih (Nat.le_of_lt hlt)
    simp only [lruBuild, traceUpTo, hlt, ↓reduceDIte]
    rw [ih']
    have hev : lruStepChoice Z r (traceUpTo Z k r (lruSchedule Z k r) m) m hlt =
        lruSchedule Z k r ⟨m, hlt⟩ := by
      have h1 := lruBuild_sched_of_lt (Z := Z) (k := k) (r := r) (m₁ := m + 1) (m₂ := T) hm
        (Nat.lt_succ_self m)
      simp only [lruSchedule, h1, lruBuild, hlt, ↓reduceDIte, ↓reduceIte, ih']
    rw [hev]

/-- The canonical `lruSchedule Z k r` satisfies the LRU policy specification `IsLRUSchedule`. -/
theorem isLRUSchedule_lruSchedule (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    IsLRUSchedule Z k r (lruSchedule Z k r) := by
  intro t
  have hsched : lruSchedule Z k r t =
      lruStepChoice Z r (traceUpTo Z k r (lruSchedule Z k r) t.val) t.val t.isLt := by
    have h1 := lruBuild_sched_of_lt (Z := Z) (k := k) (r := r) (m₁ := t.val + 1) (m₂ := T)
      (Nat.succ_le_of_lt t.isLt) (Nat.lt_succ_self t.val)
    simp only [lruSchedule, h1, lruBuild, t.isLt, ↓reduceDIte, ↓reduceIte]
    rw [lruBuild_trace_eq_traceUpTo t.val (Nat.le_of_lt t.isLt)]
  rw [hsched]
  unfold lruStepChoice
  have hcache := exec_cache_eq_traceUpTo (Z := Z) (k := k) (r := r) (e := lruSchedule Z k r)
    (Nat.le_of_lt t.isLt) (le_refl t.val)
  by_cases hcond : 1 ≤ Z ∧ Z ≤ t.val ∧ (exec Z k r (lruSchedule Z k r)).status (t.val - Z) = .miss
  · have hst := exec_status_eq_traceUpTo (Z := Z) (k := k) (r := r) (e := lruSchedule Z k r)
      (Nat.le_of_lt t.isLt) (by omega : t.val - Z < t.val)
    have hmiss' : (traceUpTo Z k r (lruSchedule Z k r) t.val).status (t.val - Z) = .miss :=
      hst ▸ hcond.2.2
    simp only [hcond.1, hcond.2.1, hcond.2.2, hmiss', and_self, ↓reduceDIte, ↓reduceIte]
    let cands := insert (r ⟨t.val - Z, by omega⟩)
      ((traceUpTo Z k r (lruSchedule Z k r) t.val).cache t.val)
    refine ⟨argminFin (fun s ↦ tLast r s t.val) cands (Finset.insert_nonempty _ _), rfl, ?_, ?_⟩
    · rw [hcache]
      exact argminFin_mem (fun s ↦ tLast r s t.val) cands (Finset.insert_nonempty _ _)
    · intro s hs
      rw [hcache] at hs
      exact argminFin_le (fun s ↦ tLast r s t.val) cands (Finset.insert_nonempty _ _) hs
  · simp only [hcond, ↓reduceDIte]
    split_ifs with hZ hmiss
    · exfalso
      have hst := exec_status_eq_traceUpTo (Z := Z) (k := k) (r := r) (e := lruSchedule Z k r)
        (Nat.le_of_lt t.isLt) (by omega : t.val - Z < t.val)
      exact hcond ⟨hZ.1, hZ.2, hst.trans hmiss⟩
    · rfl
    · rfl

/-- `lruSchedule Z k r` is always a valid schedule. -/
theorem validSchedule_lruSchedule (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    ValidSchedule Z k r (lruSchedule Z k r) :=
  validSchedule_of_isLRUSchedule (isLRUSchedule_lruSchedule Z k r)

private theorem lruStepChoice_congr {Z n T : ℕ} {r₁ r₂ : RequestSeq n T}
    {tr₁ tr₂ : ExecutionTrace n} {m : ℕ} (hm : m < T)
    (htr : tr₁ = tr₂) (hr : ∀ u : Fin T, u.val < m → r₁ u = r₂ u) :
    lruStepChoice Z r₁ tr₁ m hm = lruStepChoice Z r₂ tr₂ m hm := by
  subst htr
  unfold lruStepChoice
  split_ifs with hZ hmiss
  · have hrZ : r₁ ⟨m - Z, by omega⟩ = r₂ ⟨m - Z, by omega⟩ :=
      hr ⟨m - Z, by omega⟩ (by change m - Z < m; omega)
    have hS : insert (r₁ ⟨m - Z, by omega⟩) (tr₁.cache m) =
        insert (r₂ ⟨m - Z, by omega⟩) (tr₁.cache m) := by rw [hrZ]
    dsimp only
    congr 1
    have h1 : ∀ (S₁ S₂ : Finset (Fin n)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
        S₁ = S₂ →
        argminFin (fun s ↦ tLast r₁ s m) S₁ h₁ = argminFin (fun s ↦ tLast r₂ s m) S₂ h₂ := by
      rintro S _ h₁ h₂ rfl
      exact argminFin_congr h₁ (fun s _ ↦ tLast_congr hr)
    exact h1 _ _ _ _ hS
  · rfl
  · rfl

private theorem lruBuild_congr {Z k n T : ℕ} {r₁ r₂ : RequestSeq n T} {m : ℕ}
    (hr : ∀ u : Fin T, u.val < m → r₁ u = r₂ u) :
    (lruBuild Z k r₁ m).1 = (lruBuild Z k r₂ m).1 ∧
    (∀ t : ℕ, t < m → (lruBuild Z k r₁ m).2 t = (lruBuild Z k r₂ m).2 t) := by
  induction m with
  | zero => exact ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨htr, hsc⟩ := ih (fun u hu ↦ hr u (Nat.lt_succ_of_lt hu))
    simp only [lruBuild]
    split_ifs with hm
    · dsimp only
      have hevEq := lruStepChoice_congr (Z := Z) hm htr (fun u hu ↦ hr u (Nat.lt_succ_of_lt hu))
      refine ⟨stepTrace_congr hm htr hevEq (fun u hu ↦ hr u (Nat.lt_succ_of_le hu)), ?_⟩
      intro t ht
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
      · simp only [↓reduceIte, hevEq]
      · have hne : t ≠ m := by omega
        simp only [hne, ↓reduceIte, hsc t hlt]
    · exact ⟨htr, fun t ht ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
        · rw [lruBuild_sched_eq_none_of_ge t t (le_refl t),
            lruBuild_sched_eq_none_of_ge t t (le_refl t)]
        · exact hsc t hlt⟩

/-- **Online property of LRU** (`main.tex:357`): the eviction decision `(lruSchedule Z k r) t`
depends only on the prefix of requests up to time `t`. -/
theorem lruSchedule_online {Z k n T : ℕ} {r₁ r₂ : RequestSeq n T} {t : Fin T}
    (hr : ∀ u : Fin T, u.val ≤ t.val → r₁ u = r₂ u) :
    lruSchedule Z k r₁ t = lruSchedule Z k r₂ t := by
  have h1 := lruBuild_sched_of_lt (Z := Z) (k := k) (r := r₁) (m₁ := t.val + 1) (m₂ := T)
    (Nat.succ_le_of_lt t.isLt) (Nat.lt_succ_self t.val)
  have h2 := lruBuild_sched_of_lt (Z := Z) (k := k) (r := r₂) (m₁ := t.val + 1) (m₂ := T)
    (Nat.succ_le_of_lt t.isLt) (Nat.lt_succ_self t.val)
  simp only [lruSchedule, h1, h2]
  exact (lruBuild_congr (fun u hu ↦ hr u (Nat.le_of_lt_succ hu))).2 t.val (Nat.lt_succ_self t.val)

/-- The finite set of all valid schedules for request sequence `r`. -/
noncomputable def validSchedules (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    Finset (EvictionSchedule n T) :=
  by classical exact Finset.univ.filter (ValidSchedule Z k r)

/-- Every instance admits at least one valid schedule (e.g., `lruSchedule Z k r`). -/
theorem validSchedules_nonempty (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    (validSchedules Z k r).Nonempty := by
  classical
  refine ⟨lruSchedule Z k r, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, validSchedule_lruSchedule Z k r⟩

/-- Optimal offline latency `cost(r) = min_e cost(r, e)` (`def:dhits`, `main.tex:339-341`). -/
noncomputable def optCost (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) : ℕ :=
  ((validSchedules Z k r).image (totalLatency Z k r)).min'
    ((validSchedules_nonempty Z k r).image _)

/-- For any valid schedule `e`, `optCost Z k r ≤ totalLatency Z k r e`. -/
theorem optCost_le {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) : optCost Z k r ≤ totalLatency Z k r e := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (totalLatency Z k r)
    (by simp only [validSchedules, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv))

/-- There exists a valid schedule achieving `optCost Z k r`. -/
theorem exists_optimal_schedule (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    ∃ e : EvictionSchedule n T, ValidSchedule Z k r e ∧ totalLatency Z k r e = optCost Z k r := by
  classical
  have hmem := Finset.min'_mem ((validSchedules Z k r).image (totalLatency Z k r))
    ((validSchedules_nonempty Z k r).image _)
  obtain ⟨e, he, hcost⟩ := Finset.mem_image.mp hmem
  simp only [validSchedules, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact ⟨e, he, hcost⟩

/-- Exact correspondence `optCost Z k r = ⨅ e, cost Z k r e` in `ENat` (`def:dhits`). -/
theorem optCost_eq_iInf_cost (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    (optCost Z k r : ENat) = ⨅ e : EvictionSchedule n T, cost Z k r e := by
  apply le_antisymm
  · refine le_iInf fun e ↦ ?_
    by_cases hv : ValidSchedule Z k r e
    · rw [cost_of_valid hv]
      exact Nat.cast_le.mpr (optCost_le hv)
    · rw [cost_of_not_valid hv]
      exact le_top
  · obtain ⟨e, hv, heq⟩ := exists_optimal_schedule Z k r
    calc ⨅ e' : EvictionSchedule n T, cost Z k r e'
        ≤ cost Z k r e := iInf_le _ e
      _ = (totalLatency Z k r e : ENat) := cost_of_valid hv
      _ = (optCost Z k r : ENat) := by rw [heq]

/-- Predicate characterizing an optimal schedule `P_OPT(r)` (`main.tex:345-347`). -/
def IsOptimalSchedule (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) : Prop :=
  ValidSchedule Z k r e ∧ totalLatency Z k r e = optCost Z k r

/-- The offline optimal policy `P_OPT` (`main.tex:345-347`), outputting a valid schedule of minimal
latency on every request sequence `r`. -/
noncomputable def optPolicy (Z k n : ℕ) : CachingPolicy n :=
  fun _ r ↦ (exists_optimal_schedule Z k r).choose

/-- `optPolicy` always produces an optimal (in particular valid) schedule. -/
theorem isOptimalSchedule_optPolicy (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    IsOptimalSchedule Z k r (optPolicy Z k n T r) :=
  (exists_optimal_schedule Z k r).choose_spec

/-- `optPolicy` always produces a valid schedule. -/
theorem validSchedule_optPolicy (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    ValidSchedule Z k r (optPolicy Z k n T r) :=
  (isOptimalSchedule_optPolicy Z k r).1

/-- The latency of `optPolicy` equals `optCost`. -/
theorem totalLatency_optPolicy (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    totalLatency Z k r (optPolicy Z k n T r) = optCost Z k r :=
  (isOptimalSchedule_optPolicy Z k r).2

/-- The `ENat` cost of `optPolicy` equals `optCost`. -/
theorem cost_optPolicy (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    cost Z k r (optPolicy Z k n T r) = (optCost Z k r : ENat) := by
  rw [cost_of_valid (isOptimalSchedule_optPolicy Z k r).1, totalLatency_optPolicy]

/-! ### Competitive Ratio (Section 1.1, `main.tex:200-209`) -/

/-- Competitive ratio `CR(r, e) = cost(r, e) / cost(r)` of schedule `e` on instance `r` in `ℝ≥0∞`
(evaluating to `0` when both numerator and denominator are `0`, and `⊤` for invalid schedules). -/
noncomputable def instanceCompetitiveRatio (Z k : ℕ) {n T : ℕ}
    (r : RequestSeq n T) (e : EvictionSchedule n T) : ℝ≥0∞ :=
  by classical
  exact if ValidSchedule Z k r e then
    (totalLatency Z k r e : ℝ≥0∞) / (optCost Z k r : ℝ≥0∞)
  else ⊤

/-- If `e` is valid and satisfies the multiplicative latency bound `totalLatency ≤ c * optCost`,
then `instanceCompetitiveRatio Z k r e ≤ c`. -/
theorem instanceCompetitiveRatio_le_of_mul_le {Z k n T c : ℕ}
    {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) (hle : totalLatency Z k r e ≤ c * optCost Z k r) :
    instanceCompetitiveRatio Z k r e ≤ (c : ℝ≥0∞) := by
  classical
  simp only [instanceCompetitiveRatio, hv, ↓reduceIte]
  by_cases hopt : optCost Z k r = 0
  · have hzero : totalLatency Z k r e = 0 := by
      rw [hopt, Nat.mul_zero] at hle
      exact Nat.eq_zero_of_le_zero hle
    simp only [hzero, hopt, Nat.cast_zero, ENNReal.zero_div, zero_le]
  · refine ENNReal.div_le_of_le_mul ?_
    have hcast : (totalLatency Z k r e : ℝ≥0∞) ≤ ((c * optCost Z k r : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr hle
    simpa only [Nat.cast_mul] using hcast

/-- Asymptotic competitive ratio `CR(P) = limsup_{T → ∞} sup_{|r| = T} CR(r, P(r))` of a caching
policy `P` for fixed page universe `Fin n` (Section 1.1, `main.tex:200-209`). -/
noncomputable def competitiveRatio (Z k n : ℕ) (P : CachingPolicy n) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℕ ↦ ⨆ r : RequestSeq n T, instanceCompetitiveRatio Z k r (P T r))
    Filter.atTop

/-- If every instance has `instanceCompetitiveRatio Z k r (P T r) ≤ c`, then
`competitiveRatio Z k n P ≤ c`. -/
theorem competitiveRatio_le_of_forall {Z k n : ℕ} {P : CachingPolicy n} {c : ℝ≥0∞}
    (h : ∀ T (r : RequestSeq n T), instanceCompetitiveRatio Z k r (P T r) ≤ c) :
    competitiveRatio Z k n P ≤ c := by
  unfold competitiveRatio
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  exact Filter.Eventually.of_forall fun T ↦ iSup_le fun r ↦ h T r

/-- Asymptotic competitive ratio taken over all page universes `n ≥ k` simultaneously. -/
noncomputable def competitiveRatioUniform (Z k : ℕ) (P : ∀ n : ℕ, CachingPolicy n) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℕ ↦ ⨆ (n : ℕ) (_ : k ≤ n) (r : RequestSeq n T),
      instanceCompetitiveRatio Z k r (P n T r))
    Filter.atTop

/-- If every instance with `k ≤ n` has `instanceCompetitiveRatio Z k r (P n T r) ≤ c`, then
`competitiveRatioUniform Z k P ≤ c`. -/
theorem competitiveRatioUniform_le_of_forall {Z k : ℕ} {P : ∀ n : ℕ, CachingPolicy n} {c : ℝ≥0∞}
    (h : ∀ T n, k ≤ n → ∀ r : RequestSeq n T, instanceCompetitiveRatio Z k r (P n T r) ≤ c) :
    competitiveRatioUniform Z k P ≤ c := by
  unfold competitiveRatioUniform
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  exact Filter.Eventually.of_forall fun T ↦
    iSup_le fun n ↦ iSup_le fun hkn ↦ iSup_le fun r ↦ h T n hkn r

end Papers.arxiv_2501_16535
