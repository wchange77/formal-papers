module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Capogrosso, Luca Geretti, Marco
   Cristani, Franco Fummi, Tiziano Villa, "HermesBDD: A Multi-Core and Multi-Platform Binary
   Decision Diagram Package", arXiv:2305.00039, https://arxiv.org/abs/2305.00039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Fin.Basic

import Mathlib.Data.List.Nodup

/-!
# Concurrent Spinlock Unique Hash Table (Algorithm 3) and Memory Management

Formalizes Sections 3.2 and 3.3 (`alg:insert`, `main.tex:171-199`) of Capogrosso et al.,
*HermesBDD: A Multi-Core and Multi-Platform Binary Decision Diagram Package* (`arXiv:2305.00039`),
modeling the concurrent per-slot spinlock unique hash table on `Cslib.LTS` and analyzing static
versus dynamic doubling memory allocation.

## Main definitions

- `HashConfig`, `HashConfig.slotIndex`: hash function and bucket index `hash % elems`
  (Algorithm 3 lines 1–2, `main.tex:181-182`).
- `ThreadPC`, `ConcTableState`, `ConcTableAction`, `concurrentHashLTS`: labelled transition
  system (`Cslib.LTS`) for concurrent `lookup_or_create()` and `get_from_utable()` with per-slot
  `std::atomic_flag`-style spinlocks (`main.tex:175-189`).
- `ConcTableInv`: safety, mutual exclusion, bucket placement, key uniqueness, ID injectivity,
  and result consistency invariant.
- `rehashBuckets`: bucket table rehashing when doubling `elems ↦ 2 * elems`.
- `StaticAllocator`, `DynamicAllocator`, `DynamicAllocator.allocOne`, `DynamicAllocator.allocN`:
  static vs. dynamic doubling memory allocation models (`main.tex:192-199`).

## Main results

- `concurrentHashLTS_mtrInv`: `ConcTableInv` holds along all multi-step concurrent traces via
  `Cslib.LTS.mtrInv_of_trInv`.
- `spinlock_mutual_exclusion`: no two distinct threads simultaneously hold the spinlock or
  execute the critical section of the same hash bucket.
- `concurrent_table_unique_keys`: every key appears at most once across the entire concurrent
  unique table with a unique `(bucket, nodeId)` pair.
- `concurrent_table_monotone_entries`, `concurrent_table_consistent_results`: once inserted,
  key-to-ID mappings persist forever and all concurrent completions for the same key agree.
- `spinlock_release_in_two_steps`: any thread inside the critical section releases its slot
  spinlock in two deterministic steps.
- `rehashBuckets_mem_iff`, `rehashBuckets_nodup`: doubling and rehashing preserves exact
  key-value membership and uniqueness.
- `StaticAllocator.allocN_isSome_iff`, `StaticAllocator.allocN_eq_some`: fixed-pool static
  allocation succeeds iff `N ≤ M`.
- `DynamicAllocator.inv_allocN`, `DynamicAllocator.dynamic_cumulative_memory_lt_twice`,
  `DynamicAllocator.dynamic_amortized_copy_bound`, `DynamicAllocator.dynamic_capacity_le_max`:
  exact doubling capacity `M · 2^k`, cumulative memory `< 2 * capacity`, `O(1)` amortized copy
  bound `≤ 2 * N`, and bounded memory occupancy.
-/

public section

namespace Papers.arxiv_2305_00039

open Cslib

/-! ### Part A: Concurrent spinlock unique hash table (Algorithm 3, `main.tex:171-189`) -/

/-- Hash table configuration with `elems > 0` slots and a hash function (`main.tex:181-182`). -/
structure HashConfig (Key : Type*) where
  /-- Number of buckets in the hash table. -/
  elems : ℕ
  /-- The table has at least one bucket so `hash % elems` is well-defined. -/
  elems_pos : 0 < elems
  /-- Hash function `calculate_hash` mapping node keys to natural numbers. -/
  hashFn : Key → ℕ

/-- Bucket slot index `hash % elems` (`main.tex:182`). -/
def HashConfig.slotIndex {Key : Type*} (cfg : HashConfig Key) (k : Key) : Fin cfg.elems :=
  ⟨cfg.hashFn k % cfg.elems, Nat.mod_lt _ cfg.elems_pos⟩

/-- Program counter of a worker thread executing `lookup_or_create()` (Algorithm 3) or
`get_from_utable()` (`main.tex:177-189`). -/
inductive ThreadPC (Key : Type*) (elems : ℕ) where
  /-- Thread is idle and ready to begin an operation. -/
  | idle
  /-- Thread computed `idx = hash(key) % elems` and is spinning to acquire the slot spinlock. -/
  | hashed (key : Key) (idx : Fin elems) (isInsert : Bool)
  /-- Thread holds the spinlock for `idx` and is about to execute the table operation. -/
  | locked (key : Key) (idx : Fin elems) (isInsert : Bool)
  /-- Thread finished its bucket operation with `result` and is about to release the spinlock. -/
  | releasing (key : Key) (idx : Fin elems) (result : Option ℕ)
  /-- Thread released the spinlock and returned `result`. -/
  | done (key : Key) (result : Option ℕ)
  deriving DecidableEq

/-- Global state of the concurrent spinlock-protected unique hash table. -/
@[ext]
structure ConcTableState (Key Tid : Type*) (elems : ℕ) where
  /-- Per-slot bucket lists storing `(key, nodeId)` pairs. -/
  buckets : Fin elems → List (Key × ℕ)
  /-- Per-slot spinlock ownership (`none` = free, `some tid` = held by `tid`). -/
  lockOwner : Fin elems → Option Tid
  /-- Next fresh node identifier. -/
  nextId : ℕ
  /-- Local program counter of each worker thread. -/
  threads : Tid → ThreadPC Key elems

/-- Initial empty concurrent table state with all spinlocks free and all threads idle. -/
def ConcTableState.init (Key Tid : Type*) (elems : ℕ) : ConcTableState Key Tid elems where
  buckets := fun _ ↦ []
  lockOwner := fun _ ↦ none
  nextId := 0
  threads := fun _ ↦ .idle

/-- Lookup a key in a bucket association list. -/
def lookupBucket {Key : Type*} [DecidableEq Key] (k : Key) : List (Key × ℕ) → Option ℕ
  | [] => none
  | (k', id) :: rest => if k' = k then some id else lookupBucket k rest

/-- If `lookupBucket k l = some id`, then `(k, id) ∈ l`. -/
theorem mem_of_lookupBucket_some {Key : Type*} [DecidableEq Key] {k : Key} {l : List (Key × ℕ)}
    {id : ℕ} (h : lookupBucket k l = some id) : (k, id) ∈ l := by
  induction l with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k', id'⟩
    simp only [lookupBucket] at h
    split_ifs at h with heq
    · cases h
      subst heq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- If `lookupBucket k l = none`, then `k` does not appear as any key in `l`. -/
theorem not_mem_map_fst_of_lookupBucket_none {Key : Type*} [DecidableEq Key] {k : Key}
    {l : List (Key × ℕ)} (h : lookupBucket k l = none) : k ∉ l.map Prod.fst := by
  induction l with
  | nil => exact List.not_mem_nil
  | cons p rest ih =>
    rcases p with ⟨k', id'⟩
    simp only [lookupBucket] at h
    by_cases heq : k' = k
    · simp [heq] at h
    · simp only [heq, ↓reduceIte] at h
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact heq rfl
      · exact ih h hmem'

/-- Actions of the concurrent hash-table LTS (Algorithm 3, `main.tex:177-189`). -/
inductive ConcTableAction (Key Tid : Type*) (elems : ℕ) where
  /-- Begin `lookup_or_create` (`isInsert = true`) or `get_from_utable` (`isInsert = false`). -/
  | startOp (tid : Tid) (key : Key) (isInsert : Bool)
  /-- Atomically acquire the spinlock on `table[idx]` when unlocked. -/
  | acquireLock (tid : Tid) (idx : Fin elems)
  /-- Spin-wait while `table[idx]` is locked by another thread (`main.tex:175`). -/
  | spinWait (tid : Tid) (idx : Fin elems)
  /-- Execute lookup-or-insert (or lookup) inside the critical section. -/
  | execCritical (tid : Tid)
  /-- Release the spinlock on `table[idx]`. -/
  | releaseLock (tid : Tid)
  /-- Reset a completed thread back to `idle` for another call. -/
  | resetThread (tid : Tid)

/-- Single-step transition relation of the concurrent unique hash table. -/
inductive ConcTableStep {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) :
    ConcTableState Key Tid cfg.elems → ConcTableAction Key Tid cfg.elems →
    ConcTableState Key Tid cfg.elems → Prop
  | startOp {s : ConcTableState Key Tid cfg.elems} {tid : Tid} {key : Key} {isInsert : Bool} :
      s.threads tid = .idle →
      ConcTableStep cfg s (.startOp tid key isInsert)
        { s with
          threads := Function.update s.threads tid (.hashed key (cfg.slotIndex key) isInsert) }
  | acquireLock {s : ConcTableState Key Tid cfg.elems} {tid : Tid} {key : Key}
      {idx : Fin cfg.elems} {isInsert : Bool} :
      s.threads tid = .hashed key idx isInsert →
      s.lockOwner idx = none →
      ConcTableStep cfg s (.acquireLock tid idx)
        { s with
          lockOwner := Function.update s.lockOwner idx (some tid)
          threads := Function.update s.threads tid (.locked key idx isInsert) }
  | spinWait {s : ConcTableState Key Tid cfg.elems} {tid : Tid} {key : Key}
      {idx : Fin cfg.elems} {isInsert : Bool} :
      s.threads tid = .hashed key idx isInsert →
      s.lockOwner idx ≠ none →
      ConcTableStep cfg s (.spinWait tid idx) s
  | execInsertHit {s : ConcTableState Key Tid cfg.elems} {tid : Tid} {key : Key}
      {idx : Fin cfg.elems} {id : ℕ} :
      s.threads tid = .locked key idx true →
      s.lockOwner idx = some tid →
      lookupBucket key (s.buckets idx) = some id →
      ConcTableStep cfg s (.execCritical tid)
        { s with threads := Function.update s.threads tid (.releasing key idx (some id)) }
  | execInsertMiss {s : ConcTableState Key Tid cfg.elems} {tid : Tid} {key : Key}
      {idx : Fin cfg.elems} :
      s.threads tid = .locked key idx true →
      s.lockOwner idx = some tid →
      lookupBucket key (s.buckets idx) = none →
      ConcTableStep cfg s (.execCritical tid)
        { s with
          buckets := Function.update s.buckets idx ((key, s.nextId) :: s.buckets idx)
          nextId := s.nextId + 1
          threads := Function.update s.threads tid (.releasing key idx (some s.nextId)) }
  | execGet {s : ConcTableState Key Tid cfg.elems} {tid : Tid} {key : Key}
      {idx : Fin cfg.elems} :
      s.threads tid = .locked key idx false →
      s.lockOwner idx = some tid →
      ConcTableStep cfg s (.execCritical tid)
        { s with
          threads :=
            Function.update s.threads tid (.releasing key idx (lookupBucket key (s.buckets idx))) }
  | releaseLock {s : ConcTableState Key Tid cfg.elems} {tid : Tid} {key : Key}
      {idx : Fin cfg.elems} {res : Option ℕ} :
      s.threads tid = .releasing key idx res →
      s.lockOwner idx = some tid →
      ConcTableStep cfg s (.releaseLock tid)
        { s with
          lockOwner := Function.update s.lockOwner idx none
          threads := Function.update s.threads tid (.done key res) }
  | resetThread {s : ConcTableState Key Tid cfg.elems} {tid : Tid} {key : Key}
      {res : Option ℕ} :
      s.threads tid = .done key res →
      ConcTableStep cfg s (.resetThread tid)
        { s with threads := Function.update s.threads tid .idle }

/-- The concurrent unique hash table as a canonical `Cslib.LTS`. -/
def concurrentHashLTS {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) :
    LTS (ConcTableState Key Tid cfg.elems) (ConcTableAction Key Tid cfg.elems) where
  Tr := ConcTableStep cfg

/-- Predicate indicating that thread `tid` is currently inside the critical section for `idx`. -/
def InCriticalSection {Key Tid : Type*} {elems : ℕ} (s : ConcTableState Key Tid elems)
    (tid : Tid) (idx : Fin elems) : Prop :=
  (∃ key b, s.threads tid = .locked key idx b) ∨
    (∃ key res, s.threads tid = .releasing key idx res)

/-- Global safety and data-structure invariant of the concurrent unique hash table. -/
structure ConcTableInv {Key Tid : Type*} (cfg : HashConfig Key)
    (s : ConcTableState Key Tid cfg.elems) : Prop where
  /-- Every thread in `hashed` computed the exact hash bucket for its key. -/
  hashed_idx : ∀ tid key idx b, s.threads tid = .hashed key idx b → idx = cfg.slotIndex key
  /-- Every thread in `locked` owns the spinlock for its key's exact hash bucket. -/
  locked_owns : ∀ tid key idx b,
    s.threads tid = .locked key idx b → s.lockOwner idx = some tid ∧ idx = cfg.slotIndex key
  /-- Every thread in `releasing` still owns its spinlock and any returned ID is in the bucket. -/
  releasing_owns : ∀ tid key idx res,
    s.threads tid = .releasing key idx res →
      s.lockOwner idx = some tid ∧ idx = cfg.slotIndex key ∧
        ∀ id, res = some id → (key, id) ∈ s.buckets idx
  /-- Every completed thread returning `some id` witnessed `(key, id)` in `key`'s bucket. -/
  done_mem : ∀ tid key id,
    s.threads tid = .done key (some id) → (key, id) ∈ s.buckets (cfg.slotIndex key)
  /-- Every stored entry resides in the bucket matching `cfg.slotIndex`. -/
  bucket_slot : ∀ idx key id, (key, id) ∈ s.buckets idx → cfg.slotIndex key = idx
  /-- No key is duplicated within any bucket. -/
  bucket_nodup : ∀ idx, ((s.buckets idx).map Prod.fst).Nodup
  /-- All allocated node IDs are strictly below `nextId`. -/
  id_lt_next : ∀ idx key id, (key, id) ∈ s.buckets idx → id < s.nextId
  /-- Distinct keys never receive the same node ID. -/
  id_injective : ∀ idx₁ idx₂ k₁ k₂ id,
    (k₁, id) ∈ s.buckets idx₁ → (k₂, id) ∈ s.buckets idx₂ → k₁ = k₂ ∧ idx₁ = idx₂

/-- The initial empty state satisfies `ConcTableInv`. -/
theorem concTableInv_init {Key Tid : Type*} (cfg : HashConfig Key) :
    ConcTableInv cfg (ConcTableState.init Key Tid cfg.elems) where
  hashed_idx _ _ _ _ h := by cases h
  locked_owns _ _ _ _ h := by cases h
  releasing_owns _ _ _ _ h := by cases h
  done_mem _ _ _ h := by cases h
  bucket_slot _ _ _ h := by cases h
  bucket_nodup _ := List.nodup_nil
  id_lt_next _ _ _ h := by cases h
  id_injective _ _ _ _ _ h _ := by cases h

/-- Every single step of `concurrentHashLTS` preserves `ConcTableInv` (`Cslib.LTS.TrInv`). -/
theorem concurrentHashLTS_trInv {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) :
    (concurrentHashLTS (Tid := Tid) cfg).TrInv (ConcTableInv cfg) := by
  intro s μ s' hstep hs
  cases hstep with
  | @startOp tid key isInsert hpc =>
    refine
      { hashed_idx := fun t k i b ht ↦ ?_
        locked_owns := fun t k i b ht ↦ ?_
        releasing_owns := fun t k i r ht ↦ ?_
        done_mem := fun t k id ht ↦ ?_
        bucket_slot := hs.bucket_slot
        bucket_nodup := hs.bucket_nodup
        id_lt_next := hs.id_lt_next
        id_injective := hs.id_injective }
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self, ThreadPC.hashed.injEq] at ht
        exact ht.2.1.symm.trans (congrArg cfg.slotIndex ht.1)
      · rw [Function.update_of_ne hteq] at ht; exact hs.hashed_idx t k i b ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.locked_owns t k i b ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.releasing_owns t k i r ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.done_mem t k id ht
  | @acquireLock tid key idx isInsert hpc hfree =>
    have hidx := hs.hashed_idx tid key idx isInsert hpc
    refine
      { hashed_idx := fun t k i b ht ↦ ?_
        locked_owns := fun t k i b ht ↦ ?_
        releasing_owns := fun t k i r ht ↦ ?_
        done_mem := fun t k id ht ↦ ?_
        bucket_slot := hs.bucket_slot
        bucket_nodup := hs.bucket_nodup
        id_lt_next := hs.id_lt_next
        id_injective := hs.id_injective }
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.hashed_idx t k i b ht
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq
        simp only [Function.update_self, ThreadPC.locked.injEq] at ht
        rcases ht with ⟨rfl, rfl, rfl⟩
        exact ⟨Function.update_self idx (some t) s.lockOwner, hidx⟩
      · rw [Function.update_of_ne hteq] at ht
        obtain ⟨hown, hslot⟩ := hs.locked_owns t k i b ht
        have hine : i ≠ idx := fun hieq ↦ by subst hieq; rw [hfree] at hown; cases hown
        exact ⟨by rw [Function.update_of_ne hine]; exact hown, hslot⟩
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht
        obtain ⟨hown, hslot, hres⟩ := hs.releasing_owns t k i r ht
        have hine : i ≠ idx := fun hieq ↦ by subst hieq; rw [hfree] at hown; cases hown
        exact ⟨by rw [Function.update_of_ne hine]; exact hown, hslot, hres⟩
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.done_mem t k id ht
  | spinWait _ _ => exact hs
  | @execInsertHit tid key idx id hpc hown hlook =>
    have hslot := (hs.locked_owns tid key idx true hpc).2
    refine
      { hashed_idx := fun t k i b ht ↦ ?_
        locked_owns := fun t k i b ht ↦ ?_
        releasing_owns := fun t k i r ht ↦ ?_
        done_mem := fun t k id' ht ↦ ?_
        bucket_slot := hs.bucket_slot
        bucket_nodup := hs.bucket_nodup
        id_lt_next := hs.id_lt_next
        id_injective := hs.id_injective }
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.hashed_idx t k i b ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.locked_owns t k i b ht
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq
        simp only [Function.update_self, ThreadPC.releasing.injEq] at ht
        rcases ht with ⟨rfl, rfl, rfl⟩
        refine ⟨hown, hslot, fun id' hid' ↦ ?_⟩
        cases hid'
        exact mem_of_lookupBucket_some hlook
      · rw [Function.update_of_ne hteq] at ht; exact hs.releasing_owns t k i r ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.done_mem t k id' ht
  | @execInsertMiss tid key idx hpc hown hnone =>
    have hslot := (hs.locked_owns tid key idx true hpc).2
    have hnotmem := not_mem_map_fst_of_lookupBucket_none hnone
    have hmem_upd : ∀ i k id,
        (k, id) ∈ Function.update s.buckets idx ((key, s.nextId) :: s.buckets idx) i →
        (i = idx ∧ k = key ∧ id = s.nextId) ∨ (k, id) ∈ s.buckets i := by
      intro i k id hmem
      by_cases hi : i = idx
      · subst hi
        rw [Function.update_self] at hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead; exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr htail
      · rw [Function.update_of_ne hi] at hmem
        exact Or.inr hmem
    have hmem_mono : ∀ i p, p ∈ s.buckets i →
        p ∈ Function.update s.buckets idx ((key, s.nextId) :: s.buckets idx) i := by
      intro i p hp
      by_cases hi : i = idx
      · subst hi; rw [Function.update_self]; exact List.mem_cons_of_mem _ hp
      · rw [Function.update_of_ne hi]; exact hp
    refine
      { hashed_idx := fun t k i b ht ↦ ?_
        locked_owns := fun t k i b ht ↦ ?_
        releasing_owns := fun t k i r ht ↦ ?_
        done_mem := fun t k id' ht ↦ ?_
        bucket_slot := fun i k id hmem ↦ ?_
        bucket_nodup := fun i ↦ ?_
        id_lt_next := fun i k id hmem ↦ ?_
        id_injective := fun i₁ i₂ k₁ k₂ id h₁ h₂ ↦ ?_ }
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.hashed_idx t k i b ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.locked_owns t k i b ht
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq
        simp only [Function.update_self, ThreadPC.releasing.injEq] at ht
        rcases ht with ⟨rfl, rfl, rfl⟩
        refine ⟨hown, hslot, fun id' hid' ↦ ?_⟩
        cases hid'
        rw [Function.update_self]
        exact List.mem_cons_self
      · rw [Function.update_of_ne hteq] at ht
        obtain ⟨ho, hsl, hres⟩ := hs.releasing_owns t k i r ht
        exact ⟨ho, hsl, fun id' hid' ↦ hmem_mono i _ (hres id' hid')⟩
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht
        exact hmem_mono _ _ (hs.done_mem t k id' ht)
    · rcases hmem_upd i k id hmem with ⟨rfl, rfl, _⟩ | hold
      · exact hslot.symm
      · exact hs.bucket_slot i k id hold
    · dsimp only
      by_cases hi : i = idx
      · subst hi
        rw [Function.update_self, List.map_cons]
        exact List.nodup_cons.mpr ⟨hnotmem, hs.bucket_nodup i⟩
      · rw [Function.update_of_ne hi]
        exact hs.bucket_nodup i
    · rcases hmem_upd i k id hmem with ⟨_, _, rfl⟩ | hold
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hs.id_lt_next i k id hold)
    · rcases hmem_upd i₁ k₁ id h₁ with ⟨rfl, rfl, rfl⟩ | hold₁
      · rcases hmem_upd i₂ k₂ s.nextId h₂ with ⟨rfl, rfl, _⟩ | hold₂
        · exact ⟨rfl, rfl⟩
        · exact absurd (hs.id_lt_next i₂ k₂ s.nextId hold₂) (Nat.lt_irrefl _)
      · rcases hmem_upd i₂ k₂ id h₂ with ⟨_, _, rfl⟩ | hold₂
        · exact absurd (hs.id_lt_next i₁ k₁ s.nextId hold₁) (Nat.lt_irrefl _)
        · exact hs.id_injective i₁ i₂ k₁ k₂ id hold₁ hold₂
  | @execGet tid key idx hpc hown =>
    have hslot := (hs.locked_owns tid key idx false hpc).2
    refine
      { hashed_idx := fun t k i b ht ↦ ?_
        locked_owns := fun t k i b ht ↦ ?_
        releasing_owns := fun t k i r ht ↦ ?_
        done_mem := fun t k id' ht ↦ ?_
        bucket_slot := hs.bucket_slot
        bucket_nodup := hs.bucket_nodup
        id_lt_next := hs.id_lt_next
        id_injective := hs.id_injective }
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.hashed_idx t k i b ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.locked_owns t k i b ht
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq
        simp only [Function.update_self, ThreadPC.releasing.injEq] at ht
        rcases ht with ⟨rfl, rfl, rfl⟩
        exact ⟨hown, hslot, fun id' hid' ↦ mem_of_lookupBucket_some hid'⟩
      · rw [Function.update_of_ne hteq] at ht; exact hs.releasing_owns t k i r ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.done_mem t k id' ht
  | @releaseLock tid key idx res hpc hown =>
    obtain ⟨_, hslot, hres⟩ := hs.releasing_owns tid key idx res hpc
    refine
      { hashed_idx := fun t k i b ht ↦ ?_
        locked_owns := fun t k i b ht ↦ ?_
        releasing_owns := fun t k i r ht ↦ ?_
        done_mem := fun t k id' ht ↦ ?_
        bucket_slot := hs.bucket_slot
        bucket_nodup := hs.bucket_nodup
        id_lt_next := hs.id_lt_next
        id_injective := hs.id_injective }
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.hashed_idx t k i b ht
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht
        obtain ⟨ho, hsl⟩ := hs.locked_owns t k i b ht
        have hine : i ≠ idx := fun hieq ↦ by
          subst hieq; rw [hown] at ho; exact hteq (Option.some.inj ho).symm
        exact ⟨by rw [Function.update_of_ne hine]; exact ho, hsl⟩
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht
        obtain ⟨ho, hsl, hr⟩ := hs.releasing_owns t k i r ht
        have hine : i ≠ idx := fun hieq ↦ by
          subst hieq; rw [hown] at ho; exact hteq (Option.some.inj ho).symm
        exact ⟨by rw [Function.update_of_ne hine]; exact ho, hsl, hr⟩
    · dsimp only at ht ⊢
      by_cases hteq : t = tid
      · subst hteq
        simp only [Function.update_self, ThreadPC.done.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        rw [← hslot]
        exact hres id' rfl
      · rw [Function.update_of_ne hteq] at ht; exact hs.done_mem t k id' ht
  | @resetThread tid key res hpc =>
    refine
      { hashed_idx := fun t k i b ht ↦ ?_
        locked_owns := fun t k i b ht ↦ ?_
        releasing_owns := fun t k i r ht ↦ ?_
        done_mem := fun t k id' ht ↦ ?_
        bucket_slot := hs.bucket_slot
        bucket_nodup := hs.bucket_nodup
        id_lt_next := hs.id_lt_next
        id_injective := hs.id_injective }
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.hashed_idx t k i b ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.locked_owns t k i b ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.releasing_owns t k i r ht
    · dsimp only at ht
      by_cases hteq : t = tid
      · subst hteq; simp only [Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hteq] at ht; exact hs.done_mem t k id' ht

/-- **Multi-step invariant of `concurrentHashLTS`**: `ConcTableInv` holds at every state reachable
from `ConcTableState.init` along any interleaved trace. -/
theorem concurrentHashLTS_mtrInv {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) {trace : List (ConcTableAction Key Tid cfg.elems)}
    {s : ConcTableState Key Tid cfg.elems}
    (htr : (concurrentHashLTS cfg).MTr (ConcTableState.init Key Tid cfg.elems) trace s) :
    ConcTableInv cfg s :=
  LTS.mtrInv_of_trInv (concurrentHashLTS_trInv cfg) (ConcTableState.init Key Tid cfg.elems)
    trace s htr (concTableInv_init cfg)

/-- **Mutual exclusion of the per-slot spinlock (`main.tex:175, 184`)**: at every reachable state,
no two distinct threads are simultaneously inside the critical section for the same bucket. -/
theorem spinlock_mutual_exclusion {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) {trace : List (ConcTableAction Key Tid cfg.elems)}
    {s : ConcTableState Key Tid cfg.elems}
    (htr : (concurrentHashLTS cfg).MTr (ConcTableState.init Key Tid cfg.elems) trace s)
    {tid₁ tid₂ : Tid} {idx : Fin cfg.elems}
    (h₁ : InCriticalSection s tid₁ idx) (h₂ : InCriticalSection s tid₂ idx) :
    tid₁ = tid₂ := by
  have hinv := concurrentHashLTS_mtrInv cfg htr
  have hown₁ : s.lockOwner idx = some tid₁ := by
    rcases h₁ with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact (hinv.locked_owns tid₁ _ idx _ h).1
    · exact (hinv.releasing_owns tid₁ _ idx _ h).1
  have hown₂ : s.lockOwner idx = some tid₂ := by
    rcases h₂ with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact (hinv.locked_owns tid₂ _ idx _ h).1
    · exact (hinv.releasing_owns tid₂ _ idx _ h).1
  rw [hown₁] at hown₂
  exact Option.some.inj hown₂

private theorem eq_of_mem_nodup_fst {Key : Type*} {l : List (Key × ℕ)}
    (hnd : (l.map Prod.fst).Nodup) {k : Key} {id₁ id₂ : ℕ}
    (h₁ : (k, id₁) ∈ l) (h₂ : (k, id₂) ∈ l) : id₁ = id₂ := by
  induction l with
  | nil => cases h₁
  | cons p rest ih =>
    rcases p with ⟨k', id'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with h1 | h1
    · cases h1
      rcases List.mem_cons.mp h₂ with h2 | h2
      · cases h2; rfl
      · exact absurd (List.mem_map.mpr ⟨(k, id₂), h2, rfl⟩) hnd.1
    · rcases List.mem_cons.mp h₂ with h2 | h2
      · cases h2
        exact absurd (List.mem_map.mpr ⟨(k, id₁), h1, rfl⟩) hnd.1
      · exact ih hnd.2 h1 h2

/-- **Global key uniqueness across all buckets (`main.tex:152, 179`)**: in any reachable state,
each key maps to a unique `(bucket, nodeId)` pair. -/
theorem concurrent_table_unique_keys {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) {trace : List (ConcTableAction Key Tid cfg.elems)}
    {s : ConcTableState Key Tid cfg.elems}
    (htr : (concurrentHashLTS cfg).MTr (ConcTableState.init Key Tid cfg.elems) trace s)
    {idx₁ idx₂ : Fin cfg.elems} {k : Key} {id₁ id₂ : ℕ}
    (h₁ : (k, id₁) ∈ s.buckets idx₁) (h₂ : (k, id₂) ∈ s.buckets idx₂) :
    idx₁ = idx₂ ∧ id₁ = id₂ := by
  have hinv := concurrentHashLTS_mtrInv cfg htr
  have hidx : idx₁ = idx₂ := (hinv.bucket_slot idx₁ k id₁ h₁).symm.trans
    (hinv.bucket_slot idx₂ k id₂ h₂)
  subst hidx
  exact ⟨rfl, eq_of_mem_nodup_fst (hinv.bucket_nodup idx₁) h₁ h₂⟩

/-- **Monotonicity of bucket entries**: once `(key, id)` is stored in a bucket, it remains stored
at all future states along any concurrent execution trace. -/
theorem concurrent_table_monotone_entries {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) {s₁ s₂ : ConcTableState Key Tid cfg.elems}
    {trace : List (ConcTableAction Key Tid cfg.elems)}
    (htr : (concurrentHashLTS cfg).MTr s₁ trace s₂)
    {idx : Fin cfg.elems} {k : Key} {id : ℕ} (hmem : (k, id) ∈ s₁.buckets idx) :
    (k, id) ∈ s₂.buckets idx := by
  induction htr with
  | refl => exact hmem
  | stepL hstep _ ih =>
    apply ih
    cases hstep with
    | startOp _ | acquireLock _ _ | spinWait _ _ | execInsertHit _ _ _
    | execGet _ _ | releaseLock _ _ | resetThread _ => exact hmem
    | @execInsertMiss _ _ idx' _ _ _ =>
      dsimp only
      by_cases hi : idx = idx'
      · subst hi; rw [Function.update_self]; exact List.mem_cons_of_mem _ hmem
      · rw [Function.update_of_ne hi]; exact hmem

/-- **Linearizable result consistency**: if two concurrent threads complete operations on the same
key returning `some id₁` and `some id₂` (at any two reachable states along an execution), then
`id₁ = id₂`. -/
theorem concurrent_table_consistent_results {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) {t₁ t₂ : List (ConcTableAction Key Tid cfg.elems)}
    {s₁ s₂ : ConcTableState Key Tid cfg.elems}
    (h₁ : (concurrentHashLTS cfg).MTr (ConcTableState.init Key Tid cfg.elems) t₁ s₁)
    (h₂ : (concurrentHashLTS cfg).MTr s₁ t₂ s₂)
    {tid₁ tid₂ : Tid} {key : Key} {id₁ id₂ : ℕ}
    (hd₁ : s₁.threads tid₁ = .done key (some id₁))
    (hd₂ : s₂.threads tid₂ = .done key (some id₂)) : id₁ = id₂ := by
  have hinv₁ := concurrentHashLTS_mtrInv cfg h₁
  have hmem₁ : (key, id₁) ∈ s₂.buckets (cfg.slotIndex key) :=
    concurrent_table_monotone_entries cfg h₂ (hinv₁.done_mem tid₁ key id₁ hd₁)
  have hcomp := LTS.MTr.comp (concurrentHashLTS cfg) h₁ h₂
  have hinv₂ := concurrentHashLTS_mtrInv cfg hcomp
  have hmem₂ : (key, id₂) ∈ s₂.buckets (cfg.slotIndex key) := hinv₂.done_mem tid₂ key id₂ hd₂
  exact (concurrent_table_unique_keys cfg hcomp hmem₁ hmem₂).2

/-- **Bounded critical-section release**: any thread currently inside `locked` completes its
operation and releases the slot spinlock in exactly two transitions (`execCritical` +
`releaseLock`). -/
theorem spinlock_release_in_two_steps {Key Tid : Type*} [DecidableEq Key] [DecidableEq Tid]
    (cfg : HashConfig Key) {s : ConcTableState Key Tid cfg.elems} (hinv : ConcTableInv cfg s)
    {tid : Tid} {key : Key} {idx : Fin cfg.elems} {isInsert : Bool}
    (hpc : s.threads tid = .locked key idx isInsert) :
    ∃ s' : ConcTableState Key Tid cfg.elems,
      (concurrentHashLTS cfg).MTr s [.execCritical tid, .releaseLock tid] s' ∧
        s'.lockOwner idx = none := by
  have hown := (hinv.locked_owns tid key idx isInsert hpc).1
  cases isInsert
  · refine ⟨_, .stepL (ConcTableStep.execGet hpc hown)
      (LTS.MTr.single (concurrentHashLTS cfg)
        (ConcTableStep.releaseLock (Function.update_self tid _ _) hown)), by simp⟩
  · cases hlook : lookupBucket key (s.buckets idx) with
    | some id =>
      refine ⟨_, .stepL (ConcTableStep.execInsertHit hpc hown hlook)
        (LTS.MTr.single (concurrentHashLTS cfg)
          (ConcTableStep.releaseLock (Function.update_self tid _ _) hown)), by simp⟩
    | none =>
      refine ⟨_, .stepL (ConcTableStep.execInsertMiss hpc hown hlook)
        (LTS.MTr.single (concurrentHashLTS cfg)
          (ConcTableStep.releaseLock (Function.update_self tid _ _) hown)), by simp⟩

/-! ### Bucket rehashing on table doubling (`main.tex:196`) -/

/-- Rehash all entries from a bucket array of size `elems` into a doubled table of size
`2 * elems` using `hashFn k % (2 * elems)`. -/
def rehashBuckets {Key : Type*} (cfg : HashConfig Key)
    (buckets : Fin cfg.elems → List (Key × ℕ)) : Fin (2 * cfg.elems) → List (Key × ℕ) :=
  fun newIdx ↦
    let allEntries := (List.finRange cfg.elems).flatMap buckets
    allEntries.filter (fun p ↦ cfg.hashFn p.1 % (2 * cfg.elems) == newIdx.val)

/-- Doubling and rehashing places every entry in its exact new bucket and preserves membership. -/
theorem rehashBuckets_mem_iff {Key : Type*} (cfg : HashConfig Key)
    (buckets : Fin cfg.elems → List (Key × ℕ)) (newIdx : Fin (2 * cfg.elems)) (k : Key) (id : ℕ) :
    (k, id) ∈ rehashBuckets cfg buckets newIdx ↔
      (∃ oldIdx : Fin cfg.elems, (k, id) ∈ buckets oldIdx) ∧
        cfg.hashFn k % (2 * cfg.elems) = newIdx.val := by
  simp only [rehashBuckets, List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and,
    beq_iff_eq]

/-- Rehashing a well-formed bucket table preserves key uniqueness in every new bucket. -/
theorem rehashBuckets_nodup {Key : Type*} (cfg : HashConfig Key)
    (buckets : Fin cfg.elems → List (Key × ℕ))
    (hslot : ∀ idx k id, (k, id) ∈ buckets idx → cfg.slotIndex k = idx)
    (hnd : ∀ idx, ((buckets idx).map Prod.fst).Nodup)
    (newIdx : Fin (2 * cfg.elems)) :
    ((rehashBuckets cfg buckets newIdx).map Prod.fst).Nodup := by
  have hall : (((List.finRange cfg.elems).flatMap buckets).map Prod.fst).Nodup := by
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun i _ ↦ hnd i, ?_⟩
    exact (List.nodup_finRange cfg.elems).pairwise_of_forall_ne fun i _ j _ hij k hki hkj ↦ by
      rcases List.mem_map.mp hki with ⟨⟨k₁, id₁⟩, hmem₁, rfl⟩
      rcases List.mem_map.mp hkj with ⟨⟨k₂, id₂⟩, hmem₂, heq⟩
      simp only at heq
      subst heq
      exact hij ((hslot i k₂ id₁ hmem₁).symm.trans (hslot j k₂ id₂ hmem₂))
  have hsub : ((rehashBuckets cfg buckets newIdx).map Prod.fst).Sublist
      (((List.finRange cfg.elems).flatMap buckets).map Prod.fst) :=
    (List.filter_sublist).map Prod.fst
  exact hsub.nodup hall

/-! ### Part B: Static vs. dynamic doubling memory management (`main.tex:192-199`) -/

/-- Static memory allocator reserving a fixed contiguous capacity of `M` nodes (`main.tex:198`). -/
@[ext]
structure StaticAllocator where
  /-- Permanently reserved fixed capacity. -/
  capacity : ℕ
  /-- Currently allocated node count. -/
  used : ℕ
  /-- Allocation never exceeds reserved capacity. -/
  used_le : used ≤ capacity

/-- Allocate one node in a static allocator, succeeding iff `used < capacity`. -/
def StaticAllocator.allocOne (s : StaticAllocator) : Option StaticAllocator :=
  if h : s.used < s.capacity then
    some ⟨s.capacity, s.used + 1, h⟩
  else
    none

/-- Allocate `N` nodes sequentially in a static allocator, failing with `none` once reserved
capacity is exhausted (`main.tex:198`). -/
def StaticAllocator.allocN : ℕ → StaticAllocator → Option StaticAllocator
  | 0, s => some s
  | k + 1, s =>
    match s.allocOne with
    | none => none
    | some s' => StaticAllocator.allocN k s'

private theorem StaticAllocator.allocN_spec :
    ∀ (N : ℕ) (s : StaticAllocator),
      (∀ s', StaticAllocator.allocN N s = some s' →
        s'.capacity = s.capacity ∧ s'.used = s.used + N) ∧
      ((StaticAllocator.allocN N s).isSome ↔ s.used + N ≤ s.capacity) := by
  intro N
  induction N with
  | zero =>
    intro s
    refine ⟨fun s' h ↦ ?_, ?_⟩
    · cases h; exact ⟨rfl, by omega⟩
    · simp [StaticAllocator.allocN, s.used_le]
  | succ k ih =>
    intro s
    simp only [StaticAllocator.allocN, StaticAllocator.allocOne]
    split_ifs with hlt
    · obtain ⟨hval, hsome⟩ := ih ⟨s.capacity, s.used + 1, hlt⟩
      dsimp only at hval hsome
      refine ⟨fun s' hs' ↦ ?_, ?_⟩
      · obtain ⟨hcap, hused⟩ := hval s' hs'
        exact ⟨hcap, by omega⟩
      · rw [hsome]
        omega
    · refine ⟨fun _ h ↦ h.elim, ?_⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      omega

/-- **Static allocation capacity bound (`main.tex:198`)**: allocating `N` nodes from a static pool
of fixed capacity `M` succeeds if and only if `N ≤ M`. -/
theorem StaticAllocator.allocN_isSome_iff (M N : ℕ) :
    (StaticAllocator.allocN N ⟨M, 0, Nat.zero_le M⟩).isSome ↔ N ≤ M := by
  simpa using (StaticAllocator.allocN_spec N ⟨M, 0, Nat.zero_le M⟩).2

/-- When static allocation of `N` nodes in a capacity-`M` pool succeeds, the reserved capacity stays
fixed at `M` and `used = N`. -/
theorem StaticAllocator.allocN_eq_some {M N : ℕ} {s' : StaticAllocator}
    (h : StaticAllocator.allocN N ⟨M, 0, Nat.zero_le M⟩ = some s') :
    s'.capacity = M ∧ s'.used = N := by
  simpa using (StaticAllocator.allocN_spec N ⟨M, 0, Nat.zero_le M⟩).1 s' h

/-- Dynamic doubling memory allocator starting from `initCap > 0` and doubling capacity
`M ↦ 2 * M` whenever full (`main.tex:196`). -/
@[ext]
structure DynamicAllocator where
  /-- Initial capacity `M > 0`. -/
  initCap : ℕ
  /-- Positivity of the initial block size. -/
  initCap_pos : 0 < initCap
  /-- Number of doubling expansions performed so far. -/
  doublings : ℕ
  /-- Number of nodes currently allocated. -/
  used : ℕ
  /-- Cumulative number of nodes copied/reindexed during doublings. -/
  totalCopied : ℕ
  /-- Cumulative memory allocated across all doubling blocks (`M + 2M + ... + 2^k M`). -/
  totalAllocated : ℕ

namespace DynamicAllocator

/-- Current block capacity `M · 2^k` after `k` doublings (`main.tex:196`). -/
def capacity (d : DynamicAllocator) : ℕ := d.initCap * 2 ^ d.doublings

/-- Initial dynamic allocator with capacity `M > 0`, zero used nodes, and `M` bytes allocated. -/
def init (M : ℕ) (hM : 0 < M) : DynamicAllocator where
  initCap := M
  initCap_pos := hM
  doublings := 0
  used := 0
  totalCopied := 0
  totalAllocated := M

/-- Allocate one additional node, doubling capacity if `used = capacity`. -/
def allocOne (d : DynamicAllocator) : DynamicAllocator :=
  if d.used < d.capacity then
    { d with used := d.used + 1 }
  else
    { d with
      doublings := d.doublings + 1
      used := d.used + 1
      totalCopied := d.totalCopied + d.used
      totalAllocated := d.totalAllocated + 2 * d.capacity }

/-- Allocate `N` nodes sequentially starting from `d`. -/
def allocN (d : DynamicAllocator) : ℕ → DynamicAllocator
  | 0 => d
  | N + 1 => (d.allocN N).allocOne

/-- Structural invariant of the dynamic doubling allocator. -/
structure Inv (d : DynamicAllocator) : Prop where
  /-- Used count never exceeds current capacity. -/
  used_le_cap : d.used ≤ d.capacity
  /-- After at least one doubling, more than half of the current capacity is utilized. -/
  half_full : 0 < d.doublings → d.initCap * 2 ^ (d.doublings - 1) < d.used
  /-- Exact geometric-series copy count `M · (2^k - 1)`. -/
  copied_eq : d.totalCopied = d.initCap * (2 ^ d.doublings - 1)
  /-- Exact cumulative allocated memory `M · (2^{k+1} - 1)`. -/
  allocated_eq : d.totalAllocated = d.initCap * (2 ^ (d.doublings + 1) - 1)

/-- The initial dynamic allocator satisfies `Inv`. -/
theorem inv_init (M : ℕ) (hM : 0 < M) : (init M hM).Inv where
  used_le_cap := by simp [init, capacity]
  half_full h := by simp [init] at h
  copied_eq := by simp [init]
  allocated_eq := by simp [init]

/-- Every `allocOne` step preserves `Inv` and increments `used` by `1`. -/
theorem inv_allocOne {d : DynamicAllocator} (hd : d.Inv) :
    d.allocOne.Inv ∧ d.allocOne.used = d.used + 1 := by
  unfold allocOne
  split_ifs with hlt
  · refine ⟨⟨hlt, fun hpos ↦ lt_trans (hd.half_full hpos) (Nat.lt_succ_self _),
      hd.copied_eq, hd.allocated_eq⟩, rfl⟩
  · have heq : d.used = d.capacity := le_antisymm hd.used_le_cap (Nat.le_of_not_lt hlt)
    have hpow_pos : 1 ≤ 2 ^ d.doublings := Nat.one_le_pow _ _ (by decide)
    have hpow2_pos : 1 ≤ 2 ^ (d.doublings + 1) := Nat.one_le_pow _ _ (by decide)
    refine ⟨?_, rfl⟩
    refine
      { used_le_cap := ?_
        half_full := fun _ ↦ ?_
        copied_eq := ?_
        allocated_eq := ?_ }
    · simp only [capacity, Nat.pow_succ]
      have hM : 1 ≤ d.initCap := d.initCap_pos
      have hcap_pos : 1 ≤ d.initCap * 2 ^ d.doublings := Nat.mul_le_mul hM hpow_pos
      have h2 : d.initCap * (2 ^ d.doublings * 2) = 2 * (d.initCap * 2 ^ d.doublings) := by
        rw [Nat.mul_comm (2 ^ d.doublings) 2, ← Nat.mul_assoc, Nat.mul_comm d.initCap 2,
          Nat.mul_assoc]
      have : d.used = d.initCap * 2 ^ d.doublings := heq
      omega
    · simp only [Nat.add_sub_cancel]
      have : d.used = d.initCap * 2 ^ d.doublings := heq
      omega
    · rw [hd.copied_eq, heq, capacity]
      have h1 : 2 ^ (d.doublings + 1) - 1 = (2 ^ d.doublings - 1) + 2 ^ d.doublings := by
        rw [Nat.pow_succ]; omega
      rw [h1, Nat.mul_add]
    · rw [hd.allocated_eq, capacity]
      have h1 : 2 ^ (d.doublings + 1 + 1) - 1 =
          (2 ^ (d.doublings + 1) - 1) + 2 * 2 ^ d.doublings := by
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      rw [h1, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 d.initCap, Nat.mul_assoc]

/-- **Main invariant after `N` dynamic allocations**: `allocN` preserves `Inv` and stores all
`N` nodes. -/
theorem inv_allocN (M : ℕ) (hM : 0 < M) (N : ℕ) :
    ((init M hM).allocN N).Inv ∧ ((init M hM).allocN N).used = N := by
  induction N with
  | zero => exact ⟨inv_init M hM, rfl⟩
  | succ N ih =>
    obtain ⟨hinv, hused⟩ := ih
    obtain ⟨hinv', hused'⟩ := inv_allocOne hinv
    exact ⟨hinv', by rw [allocN, hused', hused]⟩

/-- **Exact geometric capacity and cumulative memory bound (`main.tex:196`)**: cumulative memory
allocated across all doubling steps is strictly less than twice the current block capacity. -/
theorem dynamic_cumulative_memory_lt_twice {d : DynamicAllocator} (hd : d.Inv) :
    d.totalAllocated < 2 * d.capacity := by
  rw [hd.allocated_eq, capacity]
  have hpow : 1 ≤ 2 ^ (d.doublings + 1) := Nat.one_le_pow _ _ (by decide)
  have hM : 0 < d.initCap := d.initCap_pos
  have h1 : d.initCap * (2 ^ (d.doublings + 1) - 1) + d.initCap =
      d.initCap * 2 ^ (d.doublings + 1) := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hpow]
  have h2 : d.initCap * 2 ^ (d.doublings + 1) = 2 * (d.initCap * 2 ^ d.doublings) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ d.doublings) 2, ← Nat.mul_assoc,
      Nat.mul_comm d.initCap 2, Nat.mul_assoc]
  omega

/-- **`O(1)` amortized reallocation cost (`main.tex:196`)**: inserting `N` nodes from initial
capacity `M > 0` performs at most `2 * N` total copy operations (and strictly fewer whenever
`N > 0`). -/
theorem dynamic_amortized_copy_bound (M : ℕ) (hM : 0 < M) (N : ℕ) :
    ((init M hM).allocN N).totalCopied ≤ 2 * N := by
  obtain ⟨hinv, hused⟩ := inv_allocN M hM N
  set d := (init M hM).allocN N
  cases hk : d.doublings with
  | zero =>
    rw [hinv.copied_eq, hk]
    simp
  | succ k =>
    have hhalf := hinv.half_full (by rw [hk]; exact Nat.zero_lt_succ k)
    rw [hk, Nat.add_sub_cancel] at hhalf
    rw [hinv.copied_eq, hk]
    have h1 : d.initCap * (2 ^ (k + 1) - 1) ≤ d.initCap * 2 ^ (k + 1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : d.initCap * 2 ^ (k + 1) = 2 * (d.initCap * 2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc,
        Nat.mul_comm d.initCap 2, Nat.mul_assoc]
    omega

/-- **Memory occupancy efficiency (`main.tex:196, 278`)**: after any doubling expansion, the
dynamic allocator's active capacity is strictly less than `2 * N` (more than 50% occupancy),
bounded by `max M (2 * N)` overall. -/
theorem dynamic_capacity_le_max (M : ℕ) (hM : 0 < M) (N : ℕ) :
    ((init M hM).allocN N).capacity ≤ max M (2 * N) := by
  obtain ⟨hinv, hused⟩ := inv_allocN M hM N
  set d := (init M hM).allocN N
  have hinit : d.initCap = M := by
    clear hinv hused
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [d, allocN, allocOne] at ih ⊢
      split_ifs <;> exact ih
  cases hk : d.doublings with
  | zero =>
    have hcap : d.capacity = M := by simp [capacity, hk, hinit]
    rw [hcap]
    exact le_max_left _ _
  | succ k =>
    have hhalf := hinv.half_full (by rw [hk]; exact Nat.zero_lt_succ k)
    rw [hk, Nat.add_sub_cancel] at hhalf
    have hcap : d.capacity = 2 * (d.initCap * 2 ^ k) := by
      simp only [capacity, hk, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm d.initCap 2, Nat.mul_assoc]
    have hle : d.capacity ≤ 2 * N := by omega
    exact le_trans hle (le_max_right _ _)

end DynamicAllocator

/-- Concrete non-degenerate 2-thread witness for the concurrent hash-table LTS (`alg:insert`,
`main.tex:177-189`): two worker threads on a 4-bucket table contend on the same hash bucket
(`spinWait` followed by sequential lock acquisition), insert two distinct keys `0` and `4` into
bucket `0`, and arrive at a valid `ConcTableInv` state with distinct node IDs `0` and `1`. -/
theorem concurrentHashLTS_two_thread_witness :
    let cfg : HashConfig ℕ := ⟨4, by decide, id⟩
    ∃ (sEnd : ConcTableState ℕ (Fin 2) cfg.elems) (tr : List (ConcTableAction ℕ (Fin 2) cfg.elems)),
      (concurrentHashLTS cfg).MTr (ConcTableState.init ℕ (Fin 2) cfg.elems) tr sEnd ∧
        ConcTableInv cfg sEnd ∧
        sEnd.threads 0 = .done 0 (some 0) ∧
        sEnd.threads 1 = .done 4 (some 1) ∧
        sEnd.nextId = 2 := by
  let cfg : HashConfig ℕ := ⟨4, by decide, id⟩
  let lts := concurrentHashLTS (Tid := Fin 2) cfg
  let s0 : ConcTableState ℕ (Fin 2) cfg.elems := ConcTableState.init ℕ (Fin 2) cfg.elems
  have hslot0 : cfg.slotIndex 0 = ⟨0, by decide⟩ := by simp [cfg, HashConfig.slotIndex]
  have hslot4 : cfg.slotIndex 4 = ⟨0, by decide⟩ := by simp [cfg, HashConfig.slotIndex]
  let idx0 : Fin cfg.elems := ⟨0, by decide⟩
  have h1 : lts.Tr s0 (.startOp 0 0 true)
      { s0 with threads := Function.update s0.threads 0 (.hashed 0 (cfg.slotIndex 0) true) } :=
    ConcTableStep.startOp rfl
  set s1 := { s0 with threads := Function.update s0.threads 0 (.hashed 0 (cfg.slotIndex 0) true) }
  have h2 : lts.Tr s1 (.startOp 1 4 true)
      { s1 with threads := Function.update s1.threads 1 (.hashed 4 (cfg.slotIndex 4) true) } :=
    ConcTableStep.startOp (by simp [s1, s0, ConcTableState.init])
  set s2 := { s1 with threads := Function.update s1.threads 1 (.hashed 4 (cfg.slotIndex 4) true) }
  have h3 : lts.Tr s2 (.acquireLock 0 idx0)
      { s2 with
        lockOwner := Function.update s2.lockOwner idx0 (some 0)
        threads := Function.update s2.threads 0 (.locked 0 idx0 true) } :=
    ConcTableStep.acquireLock (by simp [s2, s1, hslot0, idx0]) rfl
  set s3 := { s2 with
    lockOwner := Function.update s2.lockOwner idx0 (some 0)
    threads := Function.update s2.threads 0 (.locked 0 idx0 true) }
  have h4 : lts.Tr s3 (.spinWait 1 idx0) s3 :=
    ConcTableStep.spinWait (key := 4) (isInsert := true)
      (by simp [s3, s2, hslot4, idx0]) (by simp [s3])
  have h5 : lts.Tr s3 (.execCritical 0)
      { s3 with
        buckets := Function.update s3.buckets idx0 ((0, s3.nextId) :: s3.buckets idx0)
        nextId := s3.nextId + 1
        threads := Function.update s3.threads 0 (.releasing 0 idx0 (some s3.nextId)) } :=
    ConcTableStep.execInsertMiss (by simp [s3]) (by simp [s3]) (by simp [s3, s2, s1, s0,
      ConcTableState.init, lookupBucket])
  set s4 := { s3 with
    buckets := Function.update s3.buckets idx0 ((0, s3.nextId) :: s3.buckets idx0)
    nextId := s3.nextId + 1
    threads := Function.update s3.threads 0 (.releasing 0 idx0 (some s3.nextId)) }
  have h6 : lts.Tr s4 (.releaseLock 0)
      { s4 with
        lockOwner := Function.update s4.lockOwner idx0 none
        threads := Function.update s4.threads 0 (.done 0 (some s3.nextId)) } :=
    ConcTableStep.releaseLock (by simp [s4]) (by simp [s4, s3])
  set s5 := { s4 with
    lockOwner := Function.update s4.lockOwner idx0 none
    threads := Function.update s4.threads 0 (.done 0 (some s3.nextId)) }
  have h7 : lts.Tr s5 (.acquireLock 1 idx0)
      { s5 with
        lockOwner := Function.update s5.lockOwner idx0 (some 1)
        threads := Function.update s5.threads 1 (.locked 4 idx0 true) } :=
    ConcTableStep.acquireLock (by simp [s5, s4, s3, s2, hslot4, idx0]) (by simp [s5])
  set s6 := { s5 with
    lockOwner := Function.update s5.lockOwner idx0 (some 1)
    threads := Function.update s5.threads 1 (.locked 4 idx0 true) }
  have h8 : lts.Tr s6 (.execCritical 1)
      { s6 with
        buckets := Function.update s6.buckets idx0 ((4, s6.nextId) :: s6.buckets idx0)
        nextId := s6.nextId + 1
        threads := Function.update s6.threads 1 (.releasing 4 idx0 (some s6.nextId)) } :=
    ConcTableStep.execInsertMiss (by simp [s6]) (by simp [s6]) (by simp [s6, s5, s4, s3, s2, s1,
      s0, ConcTableState.init, lookupBucket])
  set s7 := { s6 with
    buckets := Function.update s6.buckets idx0 ((4, s6.nextId) :: s6.buckets idx0)
    nextId := s6.nextId + 1
    threads := Function.update s6.threads 1 (.releasing 4 idx0 (some s6.nextId)) }
  have h9 : lts.Tr s7 (.releaseLock 1)
      { s7 with
        lockOwner := Function.update s7.lockOwner idx0 none
        threads := Function.update s7.threads 1 (.done 4 (some s6.nextId)) } :=
    ConcTableStep.releaseLock (by simp [s7]) (by simp [s7, s6])
  set sEnd := { s7 with
    lockOwner := Function.update s7.lockOwner idx0 none
    threads := Function.update s7.threads 1 (.done 4 (some s6.nextId)) }
  have hmtr : lts.MTr s0
      [.startOp 0 0 true, .startOp 1 4 true, .acquireLock 0 idx0, .spinWait 1 idx0,
        .execCritical 0, .releaseLock 0, .acquireLock 1 idx0, .execCritical 1,
        .releaseLock 1] sEnd :=
    .stepL h1 (.stepL h2 (.stepL h3 (.stepL h4
      (.stepL h5 (.stepL h6 (.stepL h7 (.stepL h8 (LTS.MTr.single lts h9))))))))
  have hinv := concurrentHashLTS_mtrInv cfg hmtr
  refine ⟨sEnd, _, hmtr, hinv, ?_, ?_, ?_⟩
  · simp [sEnd, s7, s6, s5, s4, s3, s2, s1, s0, ConcTableState.init]
  · simp [sEnd, s7, s6, s5, s4, s3, s2, s1, s0, ConcTableState.init]
  · simp [sEnd, s7, s6, s5, s4, s3, s2, s1, s0, ConcTableState.init]

end Papers.arxiv_2305_00039
