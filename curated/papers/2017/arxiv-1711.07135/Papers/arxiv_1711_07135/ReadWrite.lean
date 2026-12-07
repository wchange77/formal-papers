module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susumu Nishimura, "Schlegel Diagram and
   Optimizable Immediate Snapshot Protocol", arXiv:1711.07135, https://arxiv.org/abs/1711.07135.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_07135.Schlegel

import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.Count

/-!
# Asynchronous SWMR Read-Write Shared Memory, `WScan`, `WOScan`, and Lemma 3.2

Formalizes the asynchronous single-writer multi-reader (SWMR) atomic register execution model
for a single shared-memory array `mem_d`, Algorithm 1's `WScan`, Algorithm 2's `WOScan`, and
Lemma 3.2 of Susumu Nishimura, *Schlegel Diagram and Optimizable
Immediate Snapshot Protocol* (`arXiv:1711.07135`, `main.tex`,
lines 731--832 and 1116--1175).

## Main definitions

* `Papers.arxiv_1711_07135.RWEvent`, `Papers.arxiv_1711_07135.RWState`,
  `Papers.arxiv_1711_07135.rwStep`, `Papers.arxiv_1711_07135.rwRun`: atomic SWMR
  write/read events and operational trace semantics on a single shared-memory array `mem`.
* `Papers.arxiv_1711_07135.WOScanTrace`, `Papers.arxiv_1711_07135.wscanResult`,
  `Papers.arxiv_1711_07135.woscanResult`, `Papers.arxiv_1711_07135.woscanOutputs`:
  well-formed asynchronous traces of `WScan(d)` (Algorithm 1) and `WOScan(d)` (Algorithm 2).

## Main results

* `Papers.arxiv_1711_07135.mem_collected_rwRun_iff`: exact trace characterization of `collect`.
* `Papers.arxiv_1711_07135.exists_last_writer_full_view`: in any well-formed SWMR trace where
  all participating processes complete `WOScan`, the last writer observes every participant's value.
* `Papers.arxiv_1711_07135.wscan_equiv_woscan`: exact stopping-condition equivalence between
  Algorithm 1 (`WScan`) and Algorithm 2 (`WOScan`).
* `Papers.arxiv_1711_07135.lem_WOScanSchlegel` (and `woscan_mem_schlegelSimplex_le`):
  **Lemma 3.2**: outputs of `WOScan(d)` form a simplex of
  `Sch_d σ`.
-/

public section

namespace Papers.arxiv_1711_07135

open Finset
open Cslib.Distributed.SetAgreement
open PreAbstractSimplicialComplex

/-! ### Atomic SWMR read-write operational semantics for a single array `mem_d` -/

section SingleArrayRW

/-- An atomic step on a single SWMR register array `mem`: either process `p` writes its private
value to `mem[p]`, or process `p` atomically reads register `mem[q]` during `collect(mem)`. -/
inductive RWEvent (P : Type*) where
  /-- Process `p` writes its private value to `mem[p]`. -/
  | write (p : P)
  /-- Process `p` atomically reads register `mem[q]`. -/
  | read (p q : P)
  deriving @[expose] DecidableEq

/-- Process executing a given atomic event. -/
@[expose]
def RWEvent.actor {P : Type*} : RWEvent P → P
  | .write p => p
  | .read p _ => p

/-- The actor of a write event is the writing process. -/
theorem RWEvent.actor_write {P : Type*} (p : P) : (RWEvent.write p).actor = p := by rfl

/-- The actor of a read event is the reading process. -/
theorem RWEvent.actor_read {P : Type*} (p q : P) : (RWEvent.read p q).actor = p := by rfl

/-- State of one SWMR register array `mem` together with each process's local `collect` buffer. -/
@[ext]
structure RWState (P V : Type*) where
  /-- Current register contents (`none` before `p` writes, `some (inp p)` after). -/
  mem : P → Option V
  /-- Set of non-empty values collected so far by each process `p`. -/
  collected : P → Finset V

/-- Initial state before any process accesses the array: all registers empty (`none`) and all
local `collect` buffers empty (`∅`). -/
def RWState.init (P V : Type*) : RWState P V where
  mem _ := none
  collected _ := ∅

/-- Execute one atomic SWMR event on `st` under private input assignment `inp : P → V`. -/
def rwStep {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    (st : RWState P V) : RWEvent P → RWState P V
  | .write p => { st with mem := Function.update st.mem p (some (inp p)) }
  | .read p q =>
    match st.mem q with
    | none => st
    | some v => { st with collected := Function.update st.collected p (insert v (st.collected p)) }

/-- Execute a finite interleaved trace of atomic SWMR events from `RWState.init`. -/
def rwRun {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    (tr : List (RWEvent P)) : RWState P V :=
  tr.foldl (rwStep inp) (RWState.init P V)

@[simp]
theorem rwRun_nil {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V) :
    rwRun inp [] = RWState.init P V := by
  rfl

theorem rwRun_append {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    (tr₁ tr₂ : List (RWEvent P)) :
    rwRun inp (tr₁ ++ tr₂) = tr₂.foldl (rwStep inp) (rwRun inp tr₁) := by
  simp [rwRun, List.foldl_append]

theorem rwRun_concat {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    (tr : List (RWEvent P)) (e : RWEvent P) :
    rwRun inp (tr ++ [e]) = rwStep inp (rwRun inp tr) e := by
  simp [rwRun, List.foldl_append]

/-- Register `mem[q]` holds `some (inp q)` after trace `tr` iff `RWEvent.write q ∈ tr`,
and `none` otherwise. -/
theorem mem_rwRun_eq {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    (tr : List (RWEvent P)) (q : P) :
    (rwRun inp tr).mem q = if RWEvent.write q ∈ tr then some (inp q) else none := by
  induction tr using List.reverseRecOn with
  | nil =>
    simp [rwRun_nil, RWState.init]
  | append_singleton tr e ih =>
    rw [rwRun_concat]
    cases e with
    | write p =>
      simp only [rwStep, Function.update_apply, List.mem_append, List.mem_singleton,
        RWEvent.write.injEq]
      by_cases hqp : q = p
      · subst hqp
        simp
      · simp [hqp, ih]
    | read p r =>
      have hmem : (rwStep inp (rwRun inp tr) (.read p r)).mem q = (rwRun inp tr).mem q := by
        simp only [rwStep]
        cases (rwRun inp tr).mem r <;> rfl
      rw [hmem, ih]
      simp

/-- Exact characterization of collected values: `v ∈ (rwRun inp tr).collected p` iff `tr`
contains a `read p q` event strictly preceded by a `write q` event with `inp q = v`. -/
theorem mem_collected_rwRun_iff {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    (tr : List (RWEvent P)) (p : P) (v : V) :
    v ∈ (rwRun inp tr).collected p ↔
      ∃ q : P, ∃ tr₁ tr₂ : List (RWEvent P),
        tr = tr₁ ++ RWEvent.read p q :: tr₂ ∧ RWEvent.write q ∈ tr₁ ∧ inp q = v := by
  induction tr using List.reverseRecOn with
  | nil =>
    simp [rwRun_nil, RWState.init]
  | append_singleton tr e ih =>
    rw [rwRun_concat]
    cases e with
    | write r =>
      have hcol : (rwStep inp (rwRun inp tr) (.write r)).collected p = (rwRun inp tr).collected p :=
        rfl
      rw [hcol, ih]
      constructor
      · rintro ⟨q, tr₁, tr₂, htr, hwr, hv⟩
        exact ⟨q, tr₁, tr₂ ++ [.write r], by rw [htr, List.append_assoc]; rfl, hwr, hv⟩
      · rintro ⟨q, tr₁, tr₂, htr, hwr, hv⟩
        cases tr₂ using List.reverseRecOn with
        | nil =>
          have hlast := congrArg List.getLast? htr
          simp at hlast
        | append_singleton tr₂' last =>
          have htr' : tr ++ [.write r] = (tr₁ ++ .read p q :: tr₂') ++ [last] := by
            simpa [List.append_assoc] using htr
          have hpref : tr = tr₁ ++ .read p q :: tr₂' := List.append_inj_left' htr' rfl
          exact ⟨q, tr₁, tr₂', hpref, hwr, hv⟩
    | read r s =>
      simp only [rwStep]
      rw [mem_rwRun_eq]
      by_cases hpr : p = r
      · subst hpr
        by_cases hws : RWEvent.write s ∈ tr
        · simp only [hws, ↓reduceIte, Function.update_self, Finset.mem_insert, ih]
          constructor
          · rintro (rfl | ⟨q, tr₁, tr₂, htr, hwr, hv⟩)
            · exact ⟨s, tr, [], by simp, hws, rfl⟩
            · exact ⟨q, tr₁, tr₂ ++ [.read p s], by rw [htr, List.append_assoc]; rfl, hwr, hv⟩
          · rintro ⟨q, tr₁, tr₂, htr, hwr, hv⟩
            cases tr₂ using List.reverseRecOn with
            | nil =>
              have htr' : tr ++ [RWEvent.read p s] = tr₁ ++ [RWEvent.read p q] := by
                simpa using htr
              have h2 : [RWEvent.read p s] = [RWEvent.read p q] := List.append_inj_right' htr' rfl
              have hqs : s = q := by simpa using h2
              exact Or.inl (hqs ▸ hv.symm)
            | append_singleton tr₂' last =>
              have htr' : tr ++ [.read p s] = (tr₁ ++ .read p q :: tr₂') ++ [last] := by
                simpa [List.append_assoc] using htr
              have hpref : tr = tr₁ ++ .read p q :: tr₂' := List.append_inj_left' htr' rfl
              exact Or.inr ⟨q, tr₁, tr₂', hpref, hwr, hv⟩
        · simp only [hws, ↓reduceIte, ih]
          constructor
          · rintro ⟨q, tr₁, tr₂, htr, hwr, hv⟩
            exact ⟨q, tr₁, tr₂ ++ [.read p s], by rw [htr, List.append_assoc]; rfl, hwr, hv⟩
          · rintro ⟨q, tr₁, tr₂, htr, hwr, hv⟩
            cases tr₂ using List.reverseRecOn with
            | nil =>
              have htr' : tr ++ [RWEvent.read p s] = tr₁ ++ [RWEvent.read p q] := by
                simpa using htr
              have h1 : tr = tr₁ := List.append_inj_left' htr' rfl
              have h2 : [RWEvent.read p s] = [RWEvent.read p q] := List.append_inj_right' htr' rfl
              have hqs : s = q := by simpa using h2
              exact absurd (h1 ▸ hqs ▸ hwr) hws
            | append_singleton tr₂' last =>
              have htr' : tr ++ [.read p s] = (tr₁ ++ .read p q :: tr₂') ++ [last] := by
                simpa [List.append_assoc] using htr
              have hpref : tr = tr₁ ++ .read p q :: tr₂' := List.append_inj_left' htr' rfl
              exact ⟨q, tr₁, tr₂', hpref, hwr, hv⟩
      · have hcol : (match (if RWEvent.write s ∈ tr then some (inp s) else none) with
            | none => rwRun inp tr
            | some v => { rwRun inp tr with
                collected := Function.update (rwRun inp tr).collected r
                  (insert v ((rwRun inp tr).collected r)) }).collected p =
            (rwRun inp tr).collected p := by
          split_ifs <;> simp [Function.update_of_ne hpr]
        rw [hcol, ih]
        constructor
        · rintro ⟨q, tr₁, tr₂, htr, hwr, hv⟩
          exact ⟨q, tr₁, tr₂ ++ [.read r s], by rw [htr, List.append_assoc]; rfl, hwr, hv⟩
        · rintro ⟨q, tr₁, tr₂, htr, hwr, hv⟩
          cases tr₂ using List.reverseRecOn with
          | nil =>
            have htr' : tr ++ [RWEvent.read r s] = tr₁ ++ [RWEvent.read p q] := by simpa using htr
            have h2 : [RWEvent.read r s] = [RWEvent.read p q] := List.append_inj_right' htr' rfl
            have hrp : r = p := (RWEvent.read.inj (List.cons.inj h2).1).1
            exact absurd hrp.symm hpr
          | append_singleton tr₂' last =>
            have htr' : tr ++ [.read r s] = (tr₁ ++ .read p q :: tr₂') ++ [last] := by
              simpa [List.append_assoc] using htr
            have hpref : tr = tr₁ ++ .read p q :: tr₂' := List.append_inj_left' htr' rfl
            exact ⟨q, tr₁, tr₂', hpref, hwr, hv⟩

/-- Appending events executed exclusively by processes other than `q` does not change `q`'s
collected view. -/
theorem collected_append_of_ne_actor {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    (tr₁ tr₂ : List (RWEvent P)) {q : P} (hne : ∀ e ∈ tr₂, e.actor ≠ q) :
    (rwRun inp (tr₁ ++ tr₂)).collected q = (rwRun inp tr₁).collected q := by
  induction tr₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton tr₂ e ih =>
    rw [← List.append_assoc, rwRun_concat]
    have hprev := ih fun e' he' => hne e' (List.mem_append_left _ he')
    have heq : e.actor ≠ q := hne e (List.mem_append_right _ (List.mem_singleton_self e))
    cases e with
    | write p => exact hprev
    | read p s =>
      simp only [RWEvent.actor] at heq
      simp only [rwStep]
      cases (rwRun inp (tr₁ ++ tr₂)).mem s with
      | none => exact hprev
      | some v =>
        simp only [Function.update_of_ne (Ne.symm heq)]
        exact hprev

/-- A well-formed asynchronous SWMR execution trace of `WScan`/`WOScan` by participating
processes `A : Finset P` on one shared-memory array:
1. only processes in `A` take steps;
2. each process writes at most once (`mem[p] ← v_p`);
3. every `collect` read `read p q` by process `p` occurs strictly after `write p`. -/
structure WOScanTrace (P : Type*) [DecidableEq P] (A : Finset P) where
  /-- Interleaved sequence of atomic SWMR writes and reads on `mem_d`. -/
  events : List (RWEvent P)
  /-- Only participating processes in `A` invoke steps on this array. -/
  only_participants : ∀ e ∈ events, e.actor ∈ A
  /-- Each process executes `mem_d[p] ← v_p` at most once. -/
  write_once : ∀ p : P, events.count (RWEvent.write p) ≤ 1
  /-- Every collect read by `p` occurs strictly after `p`'s write. -/
  write_before_read : ∀ (p q : P) (tr₁ tr₂ : List (RWEvent P)),
    events = tr₁ ++ RWEvent.read p q :: tr₂ → RWEvent.write p ∈ tr₁

/-- Set of processes that wrote to the array in `tr`. -/
def WOScanTrace.writers {P : Type*} [Fintype P] [DecidableEq P] {A : Finset P}
    (tr : WOScanTrace P A) : Finset P :=
  Finset.univ.filter fun p => RWEvent.write p ∈ tr.events

/-- Set of non-faulty (completed) processes in `tr`: processes in `A` that wrote and finished
reading every register of the array during `collect`. -/
def WOScanTrace.completed {P : Type*} [Fintype P] [DecidableEq P] {A : Finset P}
    (tr : WOScanTrace P A) : Finset P :=
  A.filter fun p => RWEvent.write p ∈ tr.events ∧ ∀ q : P, RWEvent.read p q ∈ tr.events

/-- Membership characterization for `WOScanTrace.completed`. -/
theorem WOScanTrace.mem_completed_iff {P : Type*} [Fintype P] [DecidableEq P] {A : Finset P}
    {tr : WOScanTrace P A} {p : P} :
    p ∈ tr.completed ↔
      p ∈ A ∧ RWEvent.write p ∈ tr.events ∧ ∀ q : P, RWEvent.read p q ∈ tr.events := by
  simp [WOScanTrace.completed]

theorem WOScanTrace.writers_subset {P : Type*} [Fintype P] [DecidableEq P] {A : Finset P}
    (tr : WOScanTrace P A) : tr.writers ⊆ A := by
  intro p hp
  exact tr.only_participants (.write p) (Finset.mem_filter.mp hp).2

theorem WOScanTrace.completed_subset_writers {P : Type*} [Fintype P] [DecidableEq P] {A : Finset P}
    (tr : WOScanTrace P A) : tr.completed ⊆ tr.writers := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩

theorem WOScanTrace.completed_subset {P : Type*} [Fintype P] [DecidableEq P] {A : Finset P}
    (tr : WOScanTrace P A) : tr.completed ⊆ A :=
  Finset.filter_subset _ _

/-- Every value collected by `p` in `tr` comes from a writer in `tr.writers`. -/
theorem collected_subset_writers_image {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {A : Finset P} (inp : P → V) (tr : WOScanTrace P A) (p : P) :
    (rwRun inp tr.events).collected p ⊆ tr.writers.image inp := by
  intro v hv
  obtain ⟨q, tr₁, tr₂, heq, hwr, rfl⟩ := (mem_collected_rwRun_iff inp tr.events p v).mp hv
  refine Finset.mem_image_of_mem inp (Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩)
  rw [heq]
  exact List.mem_append_left _ hwr

/-- Every value collected by `p` in `tr` belongs to `A.image inp`. -/
theorem collected_subset_participants_image {P V : Type*} [DecidableEq P] [DecidableEq V]
    {A : Finset P} (inp : P → V) (tr : WOScanTrace P A) (p : P) :
    (rwRun inp tr.events).collected p ⊆ A.image inp := by
  intro v hv
  obtain ⟨q, tr₁, tr₂, heq, hwr, rfl⟩ := (mem_collected_rwRun_iff inp tr.events p v).mp hv
  have hqA : q ∈ A := tr.only_participants (.write q) (heq ▸ List.mem_append_left _ hwr)
  exact Finset.mem_image_of_mem inp hqA

/-- Every completed process observes its own input value (`v_p ∈ view_p`). -/
theorem self_mem_collected_of_completed {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {A : Finset P} (inp : P → V) (tr : WOScanTrace P A) {p : P} (hp : p ∈ tr.completed) :
    inp p ∈ (rwRun inp tr.events).collected p := by
  have hread : RWEvent.read p p ∈ tr.events := (Finset.mem_filter.mp hp).2.2 p
  obtain ⟨tr₁, tr₂, heq⟩ := List.append_of_mem hread
  have hwr : RWEvent.write p ∈ tr₁ := tr.write_before_read p p tr₁ tr₂ heq
  exact (mem_collected_rwRun_iff inp tr.events p (inp p)).mpr ⟨p, tr₁, tr₂, heq, hwr, rfl⟩

/-- Auxiliary list lemma: every list containing at least one `RWEvent.write` has a unique last
`RWEvent.write` occurrence (no `write` appears in the suffix after it). -/
private theorem exists_last_write {P : Type*} :
    ∀ (l : List (RWEvent P)), (∃ q, RWEvent.write q ∈ l) →
      ∃ (p : P) (pre post : List (RWEvent P)),
        l = pre ++ RWEvent.write p :: post ∧ ∀ q : P, RWEvent.write q ∉ post
  | [], ⟨_, h⟩ => nomatch h
  | e :: rest, h => by
    by_cases hrest : ∃ q, RWEvent.write q ∈ rest
    · obtain ⟨p, pre, post, hEq, hno⟩ := exists_last_write rest hrest
      exact ⟨p, e :: pre, post, by simp [hEq], hno⟩
    · cases e with
      | write p =>
        refine ⟨p, [], rest, rfl, fun q hq => hrest ⟨q, hq⟩⟩
      | read r s =>
        exfalso
        obtain ⟨q, hq⟩ := h
        rcases List.mem_cons.mp hq with h0 | h0
        · cases h0
        · exact hrest ⟨q, h0⟩

/-- Auxiliary list lemma: if `x` occurs at most once in `l`, and `l = a ++ x :: b = c ++ d` with
`x ∈ c`, then `a ++ [x]` is a prefix of `c` (so every element of `a ++ [x]` belongs to `c`). -/
private theorem mem_left_of_count_le_one {α : Type*} [DecidableEq α] {x y : α}
    {l a b c d : List α} (hcount : l.count x ≤ 1) (h1 : l = a ++ x :: b) (h2 : l = c ++ d)
    (hxc : x ∈ c) (hy : y ∈ a ++ [x]) : y ∈ c := by
  have hlen_le : a.length < c.length := by
    by_contra hge
    have hcle : c.length ≤ a.length := Nat.le_of_not_lt hge
    have htake : l.take a.length = a := by
      rw [h1, List.take_left]
    have hctake : c = l.take c.length := by rw [h2, List.take_left]
    have htake_eq : a.take c.length = c := by
      rw [← htake, List.take_take, Nat.min_eq_left hcle, ← hctake]
    have ha_eq : a = c ++ a.drop c.length := by
      conv_lhs => rw [← List.take_append_drop c.length a]
      rw [htake_eq]
    have hcount_ge : 2 ≤ l.count x := by
      rw [h1, ha_eq, List.count_append, List.count_append, List.count_cons_self]
      have hpos : 1 ≤ c.count x := List.count_pos_iff.mpr hxc
      omega
    omega
  have ha_sub_c : a ++ [x] = c.take (a.length + 1) := by
    have h1' : l = (a ++ [x]) ++ b := by simpa [List.append_assoc] using h1
    have htake1 : l.take (a.length + 1) = a ++ [x] := by
      rw [h1', List.take_append_of_le_length (by simp)]
      have hlen : (a ++ [x]).length = a.length + 1 := by simp
      rw [← hlen, List.take_length]
    have htake2 : l.take (a.length + 1) = c.take (a.length + 1) := by
      rw [h2, List.take_append_of_le_length (by omega)]
    exact htake1.symm.trans htake2
  have : y ∈ c.take (a.length + 1) := ha_sub_c ▸ hy
  exact List.mem_of_mem_take this

/-- **Last-writer-sees-all theorem**: if every participating process in a nonempty set `A`
completes `WOScan` in `tr`, then the last writer `p* ∈ A` collects the entire input simplex
`A.image inp`. -/
theorem exists_last_writer_full_view {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {A : Finset P} (hAne : A.Nonempty) (inp : P → V) (tr : WOScanTrace P A)
    (hfull : tr.completed = A) :
    ∃ p ∈ A, (rwRun inp tr.events).collected p = A.image inp := by
  have hwr_of_mem : ∀ q ∈ A, RWEvent.write q ∈ tr.events := by
    intro q hq
    have hqComp : q ∈ tr.completed := hfull.symm ▸ hq
    exact (Finset.mem_filter.mp hqComp).2.1
  obtain ⟨p₀, hp₀A⟩ := hAne
  obtain ⟨p, pre, post, hEq, hnoPost⟩ := exists_last_write tr.events ⟨p₀, hwr_of_mem p₀ hp₀A⟩
  have hpA : p ∈ A := tr.only_participants (.write p) (by rw [hEq]; simp)
  have hp_comp : p ∈ tr.completed := hfull.symm ▸ hpA
  refine ⟨p, hpA, Subset.antisymm (collected_subset_participants_image inp tr p) ?_⟩
  intro v hv
  obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hv
  have hq_wr : RWEvent.write q ∈ tr.events := hwr_of_mem q hqA
  have hq_pre : RWEvent.write q ∈ pre ++ [RWEvent.write p] := by
    rw [hEq] at hq_wr
    rcases List.mem_append.mp hq_wr with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with heq | hpost
      · exact List.mem_append_right _ (List.mem_singleton.mpr heq)
      · exact absurd hpost (hnoPost q)
  have hread : RWEvent.read p q ∈ tr.events := (Finset.mem_filter.mp hp_comp).2.2 q
  obtain ⟨u₁, u₂, huEq⟩ := List.append_of_mem hread
  have hp_in_u₁ : RWEvent.write p ∈ u₁ := tr.write_before_read p q u₁ u₂ huEq
  have hq_in_u₁ : RWEvent.write q ∈ u₁ :=
    mem_left_of_count_le_one (tr.write_once p) hEq huEq hp_in_u₁ hq_pre
  exact (mem_collected_rwRun_iff inp tr.events p (inp q)).mpr ⟨q, u₁, u₂, huEq, hq_in_u₁, rfl⟩

/-! ### Algorithm 1 (`WScan`), Algorithm 2 (`WOScan`), and Lemma 3.2 -/

/-- Return value of `WScan(d)` (Algorithm 1, `main.tex`, lines 816--820) for process `p`. -/
def wscanResult {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    {A : Finset P} (tr : WOScanTrace P A) (p : P) : StepView P V :=
  ⟨p, (rwRun inp tr.events).collected p⟩

@[simp]
theorem wscanResult_proc {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    {A : Finset P} (tr : WOScanTrace P A) (p : P) :
    (wscanResult inp tr p).proc = p := by
  rfl

@[simp]
theorem wscanResult_seen {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V)
    {A : Finset P} (tr : WOScanTrace P A) (p : P) :
    (wscanResult inp tr p).seen = (rwRun inp tr.events).collected p := by
  rfl

/-- Return value of `WOScan(d)` (Algorithm 2, `main.tex`, lines 1123--1129) for process `p`:
returns `Sum.inr ⟨p, view⟩` if `|view| = d + 1`, and `Sum.inl (inp p)` otherwise. -/
def woscanResult {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V) (d : ℕ)
    {A : Finset P} (tr : WOScanTrace P A) (p : P) : V ⊕ StepView P V :=
  let view := (rwRun inp tr.events).collected p
  if view.card = d + 1 then Sum.inr ⟨p, view⟩ else Sum.inl (inp p)

/-- Equivalence of the stopping condition of Algorithm 1 (`IS(d)`) and Algorithm 2 (`IS'(d)`)
at round `d` (`main.tex`, line 1144): `WOScan(d)` returns a non-`v_p` value iff `WScan(d)`
witnesses `d + 1` values, and in that case both return the exact same `StepView`. -/
theorem wscan_equiv_woscan {P V : Type*} [DecidableEq P] [DecidableEq V] (inp : P → V) (d : ℕ)
    {A : Finset P} (tr : WOScanTrace P A) (p : P) :
    (woscanResult inp d tr p ≠ Sum.inl (inp p) ↔ (wscanResult inp tr p).seen.card = d + 1) ∧
    ((wscanResult inp tr p).seen.card = d + 1 →
      woscanResult inp d tr p = Sum.inr (wscanResult inp tr p)) := by
  simp only [woscanResult, wscanResult]
  constructor
  · split_ifs with h <;> simp [h]
  · intro h
    simp [h]

/-- The set `τ` of results returned by all non-faulty (completed) processes in `WOScan(d)`. -/
def woscanOutputs {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (inp : P → V) (d : ℕ)
    {A : Finset P} (tr : WOScanTrace P A) : Finset (V ⊕ StepView P V) :=
  tr.completed.image (woscanResult inp d tr)

/-- Membership characterization for `woscanOutputs`. -/
theorem mem_woscanOutputs_iff {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {inp : P → V} {d : ℕ} {A : Finset P} {tr : WOScanTrace P A} {x : V ⊕ StepView P V} :
    x ∈ woscanOutputs inp d tr ↔ ∃ p ∈ tr.completed, woscanResult inp d tr p = x := by
  simp [woscanOutputs]

/-- Helper: characterizing when `woscanResult inp d tr p = Sum.inl v`. -/
theorem woscanResult_eq_inl_iff {P V : Type*} [DecidableEq P] [DecidableEq V] {inp : P → V}
    {d : ℕ} {A : Finset P} {tr : WOScanTrace P A} {p : P} {v : V} :
    woscanResult inp d tr p = Sum.inl v ↔
      ((rwRun inp tr.events).collected p).card ≠ d + 1 ∧ inp p = v := by
  simp only [woscanResult]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Helper: characterizing when `woscanResult inp d tr p = Sum.inr w`. -/
theorem woscanResult_eq_inr_iff {P V : Type*} [DecidableEq P] [DecidableEq V] {inp : P → V}
    {d : ℕ} {A : Finset P} {tr : WOScanTrace P A} {p : P} {w : StepView P V} :
    woscanResult inp d tr p = Sum.inr w ↔
      ((rwRun inp tr.events).collected p).card = d + 1 ∧
        ({ proc := p, seen := (rwRun inp tr.events).collected p } : StepView P V) = w := by
  simp only [woscanResult]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Generalized Lemma 3.2** (supporting `|A| ≤ d + 1`, used in the induction of Lemma 3.3):
if at most `d + 1` distinct processes `A` with colors matching `color (inp p) = p` participate in
`WOScan(d)` and `σ = A.image inp`, then the set `τ = woscanOutputs inp d tr` of results returned
by non-faulty processes satisfies `τ.Nonempty → τ ∈ Sch_d σ`. -/
theorem woscan_mem_schlegelSimplex_le {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {color : V → P} {inp : P → V} {A : Finset P} {d : ℕ}
    (hcol : ∀ p ∈ A, color (inp p) = p)
    (hcard_le : A.card ≤ d + 1)
    (tr : WOScanTrace P A) :
    (woscanOutputs inp d tr).Nonempty →
      woscanOutputs inp d tr ∈ schlegelSimplex color d (A.image inp) := by
  intro hne
  have hinj : (A : Set P).InjOn inp := fun p₁ hp₁ p₂ hp₂ heq => by
    have := congrArg color heq
    rwa [hcol p₁ hp₁, hcol p₂ hp₂] at this
  have hσ_card : (A.image inp).card = A.card := Finset.card_image_of_injOn hinj
  have hσ_chr : IsChromaticSimplex color (A.image inp) := by
    refine isChromaticSimplex_iff.mpr fun v₁ hv₁ v₂ hv₂ hce => ?_
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hv₂
    rw [hcol p₁ hp₁, hcol p₂ hp₂] at hce
    rw [hce]
  have hview_sub : ∀ p, (rwRun inp tr.events).collected p ⊆ A.image inp :=
    collected_subset_participants_image inp tr
  by_cases hcard_eq : A.card = d + 1
  · have hσ_eq : (A.image inp).card = d + 1 := hσ_card.trans hcard_eq
    rw [mem_schlegelSimplex_of_card_eq hσ_eq hσ_chr]
    have hL_sub : (woscanOutputs inp d tr).toLeft ⊆ A.image inp := by
      intro v hv
      obtain ⟨p, hp, hres⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hv)
      obtain ⟨-, rfl⟩ := woscanResult_eq_inl_iff.mp hres
      exact Finset.mem_image_of_mem inp (tr.completed_subset hp)
    have hR_spec : ∀ w ∈ (woscanOutputs inp d tr).toRight,
        w.seen = A.image inp ∧ w.proc ∈ (A.image inp).image color := by
      intro w hw
      obtain ⟨p, hp, hres⟩ := Finset.mem_image.mp (Finset.mem_toRight.mp hw)
      obtain ⟨hcard_p, rfl⟩ := woscanResult_eq_inr_iff.mp hres
      have heq_view : (rwRun inp tr.events).collected p = A.image inp :=
        Finset.eq_of_subset_of_card_le (hview_sub p) (by omega)
      refine ⟨heq_view, Finset.mem_image.mpr ⟨inp p,
        Finset.mem_image_of_mem inp (tr.completed_subset hp),
        hcol p (tr.completed_subset hp)⟩⟩
    have hdisj : Disjoint ((woscanOutputs inp d tr).toLeft.image color)
        ((woscanOutputs inp d tr).toRight.image StepView.proc) := by
      rw [Finset.disjoint_left]
      intro c hcL hcR
      obtain ⟨v, hvL, rfl⟩ := Finset.mem_image.mp hcL
      obtain ⟨p₁, hp₁, hres₁⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hvL)
      obtain ⟨w, hwR, hwcol⟩ := Finset.mem_image.mp hcR
      obtain ⟨p₂, hp₂, hres₂⟩ := Finset.mem_image.mp (Finset.mem_toRight.mp hwR)
      obtain ⟨h1, rfl⟩ := woscanResult_eq_inl_iff.mp hres₁
      obtain ⟨h2, rfl⟩ := woscanResult_eq_inr_iff.mp hres₂
      have hp12 : p₁ = p₂ := (hcol p₁ (tr.completed_subset hp₁)).symm.trans hwcol.symm
      exact h1 (hp12 ▸ h2)
    have hL_ss : (woscanOutputs inp d tr).toLeft ⊂ A.image inp := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hL_sub, fun heq => ?_⟩
      by_cases hfull : tr.completed = A
      · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p, hpA, hview_p⟩ := exists_last_writer_full_view hAne inp tr hfull
        have hp_comp : p ∈ tr.completed := hfull.symm ▸ hpA
        have hR_mem : ({ proc := p, seen := A.image inp } : StepView P V) ∈
            (woscanOutputs inp d tr).toRight := by
          rw [Finset.mem_toRight]
          refine Finset.mem_image.mpr ⟨p, hp_comp, ?_⟩
          simp [woscanResult, hview_p, hσ_eq]
        have hL_mem : inp p ∈ (woscanOutputs inp d tr).toLeft :=
          heq.symm ▸ Finset.mem_image_of_mem inp hpA
        have hcL : p ∈ (woscanOutputs inp d tr).toLeft.image color :=
          Finset.mem_image.mpr ⟨inp p, hL_mem, hcol p hpA⟩
        have hcR : p ∈ (woscanOutputs inp d tr).toRight.image StepView.proc :=
          Finset.mem_image.mpr ⟨⟨p, A.image inp⟩, hR_mem, rfl⟩
        exact Finset.disjoint_left.mp hdisj hcL hcR
      · have hss : tr.completed ⊂ A :=
          Finset.ssubset_iff_subset_ne.mpr ⟨tr.completed_subset, hfull⟩
        obtain ⟨p, hpA, hpNot⟩ := Finset.exists_of_ssubset hss
        have hp_inL : inp p ∈ (woscanOutputs inp d tr).toLeft :=
          heq.symm ▸ Finset.mem_image_of_mem inp hpA
        obtain ⟨q, hqComp, hresq⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hp_inL)
        obtain ⟨-, hqp⟩ := woscanResult_eq_inl_iff.mp hresq
        have heq_qp : q = p := hinj (tr.completed_subset hqComp) hpA hqp
        exact hpNot (heq_qp ▸ hqComp)
    exact ⟨hne, hL_ss, hR_spec, hdisj⟩
  · have hσ_ne : (A.image inp).card ≠ d + 1 := by omega
    rw [schlegelSimplex_of_card_ne color hσ_ne]
    refine mem_map_iff.mpr ⟨(woscanOutputs inp d tr).toLeft, mem_simplex.mpr ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hlt : ((rwRun inp tr.events).collected p).card < d + 1 := by
        have := Finset.card_le_card (hview_sub p)
        omega
      refine ⟨inp p, Finset.mem_toLeft.mpr (Finset.mem_image.mpr ⟨p, hp, ?_⟩)⟩
      simp [woscanResult, Nat.ne_of_lt hlt]
    · intro v hv
      obtain ⟨p, hp, hres⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hv)
      obtain ⟨-, rfl⟩ := woscanResult_eq_inl_iff.mp hres
      exact Finset.mem_image_of_mem inp (tr.completed_subset hp)
    · ext (v | w)
      · simp
      · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
        intro hw
        obtain ⟨p, _, hres⟩ := Finset.mem_image.mp hw
        obtain ⟨hcard_p, -⟩ := woscanResult_eq_inr_iff.mp hres
        have := Finset.card_le_card (hview_sub p)
        omega

/-- **Lemma 3.2** (`\label{lem:WOScanSchlegel}`, `main.tex`, lines 1160--1166):
suppose `WOScan(d)` has been called by `d + 1` distinct processes `A` with private input simplex
`σ = A.image inp` (`color (inp p) = p`). Then the set `τ = woscanOutputs inp d tr` of results
returned by non-faulty processes lies in `Sch_d σ` (whenever `τ` is nonempty; `∅` is the
`(-1)`-simplex). -/
theorem lem_WOScanSchlegel {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {color : V → P} {inp : P → V} {A : Finset P} {d : ℕ}
    (hcol : ∀ p ∈ A, color (inp p) = p)
    (hcard : A.card = d + 1)
    (tr : WOScanTrace P A) :
    (woscanOutputs inp d tr).Nonempty →
      woscanOutputs inp d tr ∈ schlegelSimplex color d (A.image inp) :=
  woscan_mem_schlegelSimplex_le hcol (le_of_eq hcard) tr

/-- Cardinality bound on the undecided (`Sum.inl`) outputs of `WOScan(d)`: when `|A| ≤ d + 1`,
at most `d` processes return their own input value `Sum.inl (inp p)`. -/
theorem card_toLeft_woscanOutputs_le {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {color : V → P} {inp : P → V} {A : Finset P} {d : ℕ}
    (hcol : ∀ p ∈ A, color (inp p) = p)
    (hcard_le : A.card ≤ d + 1)
    (tr : WOScanTrace P A) :
    (woscanOutputs inp d tr).toLeft.card ≤ d := by
  rcases (woscanOutputs inp d tr).eq_empty_or_nonempty with h0 | hne
  · have hL0 : (∅ : Finset (V ⊕ StepView P V)).toLeft = ∅ := by ext v; simp
    rw [h0, hL0]
    simp
  · have hmem := woscan_mem_schlegelSimplex_le hcol hcard_le tr hne
    have hinj : (A : Set P).InjOn inp := fun p₁ hp₁ p₂ hp₂ heq => by
      have := congrArg color heq
      rwa [hcol p₁ hp₁, hcol p₂ hp₂] at this
    have hσ_card : (A.image inp).card = A.card := Finset.card_image_of_injOn hinj
    have hσ_chr : IsChromaticSimplex color (A.image inp) := by
      refine isChromaticSimplex_iff.mpr fun v₁ hv₁ v₂ hv₂ hce => ?_
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hv₂
      rw [hcol p₁ hp₁, hcol p₂ hp₂] at hce
      rw [hce]
    by_cases hcard_eq : A.card = d + 1
    · have hss := ((mem_schlegelSimplex_of_card_eq (hσ_card.trans hcard_eq) hσ_chr).mp hmem).2.1
      have hlt := Finset.card_lt_card hss
      omega
    · rw [schlegelSimplex_of_card_ne color (by omega)] at hmem
      obtain ⟨α, hα, hEq⟩ := mem_map_iff.mp hmem
      have hL : (woscanOutputs inp d tr).toLeft = α := by
        rw [← hEq]; ext v; simp
      rw [hL]
      have hle := Finset.card_le_card (mem_simplex.mp hα).2
      omega

end SingleArrayRW

end Papers.arxiv_1711_07135
