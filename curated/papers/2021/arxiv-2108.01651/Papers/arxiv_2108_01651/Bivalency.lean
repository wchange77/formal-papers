module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Yu Cheng Chan, Vassos Hadzilacos,
   Xing Hu, Sam Toueg, "An Impossibility Result on Strong Linearizability in Message-Passing
   Systems", arXiv:2108.01651, https://arxiv.org/abs/2108.01651. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01651.MessagePassing
import Mathlib.Data.Finset.Card

/-!
# Asynchronous FLP Bivalency and Fair Scheduler Engine

Shared deterministic asynchronous message-passing execution model (`AsyncSystem`), step
commutativity lemmas, fair round-robin infinite scheduler (`exists_fair_exec_on`), and the
FLP bivalency step and infinite bivalent execution constructions (`bivalent_in_D`,
`exists_fair_bivalent_exec`) used by both `Theorem thm:ToS` (Section 3.1) and `Theorem thm:2W1R`
(Section 3.2) of `arXiv:2108.01651`.

## Main definitions

* `Papers.arxiv_2108_01651.AsyncConfig`, `Papers.arxiv_2108_01651.AsyncStep`,
  `Papers.arxiv_2108_01651.AsyncSystem`:
  deterministic asynchronous FLP message-passing systems with null receives (`none`).
* `Papers.arxiv_2108_01651.AsyncCorrect`, `Papers.arxiv_2108_01651.AsyncReliable`:
  correctness (infinitely many steps) and reliable message delivery.
* `Papers.arxiv_2108_01651.AsyncSystem.IsValent`,
  `Papers.arxiv_2108_01651.AsyncSystem.IsBivalent`,
  `Papers.arxiv_2108_01651.AsyncSystem.IsUnivalent`,
  `Papers.arxiv_2108_01651.AsyncSystem.ReachWithout`,
  `Papers.arxiv_2108_01651.AsyncSystem.IsInD`:
  valence, bivalence, univalence, `e`-avoiding reachability `C_{-e}`, and `D = e(C_{-e})`.

## Main results

* `Papers.arxiv_2108_01651.AsyncSystem.exists_fair_exec_on`:
  constructs an infinite execution from any configuration in which exactly the processes in a
  nonempty finite set `ps` step infinitely often and receive every message addressed to them.
* `Papers.arxiv_2108_01651.AsyncSystem.bivalent_in_D`:
  core FLP bivalency step showing `D = e(C_{-e})` contains a bivalent configuration.
* `Papers.arxiv_2108_01651.AsyncSystem.exists_fair_bivalent_exec`:
  constructs an infinite fair execution in which every traversed configuration is bivalent.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib

/-! ### Deterministic asynchronous FLP systems -/

/-- Global configuration of a deterministic asynchronous message-passing algorithm: in-flight
message buffer and per-process local states. -/
@[ext]
structure AsyncConfig (P M W : Type*) where
  /-- Unordered multiset of messages sent but not yet received. -/
  msgs : Multiset (Msg P M)
  /-- Per-process local state. -/
  proc : P → W

/-- A single asynchronous FLP step `e = (p, m)` where process `proc` attempts to receive `msg`
(`none` models `m = ⊥`). -/
@[ext]
structure AsyncStep (P M : Type*) where
  /-- Process taking the step. -/
  proc : P
  /-- Message received, or `none` if no message is received. -/
  msg : Option M
  deriving @[expose] DecidableEq

/-- Deterministic asynchronous FLP message-passing algorithm over processes `P`, message payloads
`M`, and local process states `W`. -/
structure AsyncSystem (P M W : Type*) where
  /-- Initial local state of each process. -/
  init : P → W
  /-- Deterministic local transition: given process `p`, local state `w`, and received message
  `m?` (`none` for `⊥`), returns `(nextState, outgoingMsgs)`. -/
  step : P → W → Option M → W × Multiset (Msg P M)

/-- Process `p` is correct in an infinite `AsyncStep` execution if it takes infinitely many
steps. -/
@[expose]
def AsyncCorrect {P M : Type*} (p : P) (xs : ωSequence (AsyncStep P M)) : Prop :=
  ∀ k : ℕ, ∃ j ≥ k, (xs j).proc = p

/-- Reliable communication in an infinite `AsyncSystem` execution: every message sent to a
correct process is eventually received. -/
@[expose]
def AsyncReliable {P M W : Type*} (ss : ωSequence (AsyncConfig P M W))
    (xs : ωSequence (AsyncStep P M)) : Prop :=
  ∀ (m : Msg P M) (k : ℕ), m ∈ (ss k).msgs → AsyncCorrect m.dest xs →
    ∃ j ≥ k, xs j = ⟨m.dest, some m.body⟩

namespace AsyncSystem

variable {P M W : Type*}

/-- Initial configuration of `A`: empty message buffer and every process at `A.init`. -/
@[expose]
def initConfig (A : AsyncSystem P M W) : AsyncConfig P M W where
  msgs := 0
  proc := A.init

/-- Applicability predicate for step `e = (p, m?)` at configuration `c`. -/
@[expose]
def Enabled (e : AsyncStep P M) (c : AsyncConfig P M W) : Prop :=
  ∀ m, e.msg = some m → ⟨e.proc, m⟩ ∈ c.msgs

/-- Apply step `e` deterministically to configuration `c`. -/
@[expose]
def applyStep [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W) (e : AsyncStep P M)
    (c : AsyncConfig P M W) : AsyncConfig P M W :=
  let res := A.step e.proc (c.proc e.proc) e.msg
  let msgs' :=
    match e.msg with
    | some m => c.msgs.erase ⟨e.proc, m⟩ + res.2
    | none => c.msgs + res.2
  { msgs := msgs'
    proc := Function.update c.proc e.proc res.1 }

@[simp]
theorem applyStep_msgs_none [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W) (p : P)
    (c : AsyncConfig P M W) :
    (A.applyStep ⟨p, none⟩ c).msgs = c.msgs + (A.step p (c.proc p) none).2 :=
  rfl

@[simp]
theorem applyStep_msgs_some [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W) (p : P) (m : M)
    (c : AsyncConfig P M W) :
    (A.applyStep ⟨p, some m⟩ c).msgs =
      c.msgs.erase ⟨p, m⟩ + (A.step p (c.proc p) (some m)).2 :=
  rfl

theorem applyStep_msgs [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (e : AsyncStep P M) (c : AsyncConfig P M W) :
    (A.applyStep e c).msgs =
      (match e.msg with
      | some m => c.msgs.erase ⟨e.proc, m⟩
      | none => c.msgs) + (A.step e.proc (c.proc e.proc) e.msg).2 := by
  cases e with
  | mk p m? => cases m? <;> rfl

theorem applyStep_proc_self [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (e : AsyncStep P M) (c : AsyncConfig P M W) :
    (A.applyStep e c).proc e.proc = (A.step e.proc (c.proc e.proc) e.msg).1 := by
  simp [applyStep]

@[simp]
theorem applyStep_proc_ne [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (e : AsyncStep P M) (c : AsyncConfig P M W) {q : P} (h : q ≠ e.proc) :
    (A.applyStep e c).proc q = c.proc q := by
  simp [applyStep, Function.update_of_ne h]

theorem applyStep_proc [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (e : AsyncStep P M) (c : AsyncConfig P M W) :
    (A.applyStep e c).proc =
      Function.update c.proc e.proc (A.step e.proc (c.proc e.proc) e.msg).1 :=
  rfl

/-- Labelled transition system of `A`. -/
@[expose]
def lts [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W) :
    LTS (AsyncConfig P M W) (AsyncStep P M) where
  Tr c e c' := Enabled e c ∧ c' = A.applyStep e c

/-- Configuration `c` is reachable from `A.initConfig`. -/
@[expose]
def Reachable [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (c : AsyncConfig P M W) : Prop :=
  A.lts.CanReach A.initConfig c

/-- The initial configuration is reachable. -/
theorem reachable_init [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W) :
    A.Reachable A.initConfig :=
  LTS.CanReach.refl A.lts A.initConfig

/-- Reachability is closed under `CanReach`. -/
theorem Reachable.trans [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {c c' : AsyncConfig P M W} (hc : A.Reachable c) (hcc' : A.lts.CanReach c c') :
    A.Reachable c' := by
  obtain ⟨xs, hxs⟩ := hc
  obtain ⟨ys, hys⟩ := hcc'
  exact ⟨xs ++ ys, LTS.MTr.comp A.lts hxs hys⟩

/-- Null receive steps `(p, none)` are always enabled. -/
theorem enabled_none (p : P) (c : AsyncConfig P M W) :
    Enabled (⟨p, none⟩ : AsyncStep P M) c := by
  intro _ h
  cases h

/-- Single-step determinism of `A.lts`. -/
theorem tr_det [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {c c₁ c₂ : AsyncConfig P M W} {e : AsyncStep P M}
    (h₁ : A.lts.Tr c e c₁) (h₂ : A.lts.Tr c e c₂) : c₁ = c₂ :=
  h₁.2.trans h₂.2.symm

/-- Multistep determinism of `A.lts`. -/
theorem mTr_det [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {c c₁ c₂ : AsyncConfig P M W} {xs : List (AsyncStep P M)}
    (h₁ : A.lts.MTr c xs c₁) (h₂ : A.lts.MTr c xs c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | refl => cases h₂; rfl
  | stepL htr _ ih =>
    cases h₂ with
    | stepL htr' hmtr' =>
      obtain rfl := tr_det htr htr'
      exact ih hmtr'

/-! ### Message persistence and step commutativity -/

/-- Any message `m ∈ c.msgs` remains in `c'.msgs` after any transition `e ≠ ⟨m.dest, some m.body⟩`.
-/
theorem tr_mem_msgs_of_ne [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {c c' : AsyncConfig P M W} {e : AsyncStep P M} {m : Msg P M}
    (hm : m ∈ c.msgs) (hne : e ≠ ⟨m.dest, some m.body⟩) (htr : A.lts.Tr c e c') :
    m ∈ c'.msgs := by
  obtain ⟨_, rfl⟩ := htr
  dsimp only [applyStep]
  cases hmsg : e.msg with
  | none =>
    exact Multiset.mem_add.mpr (Or.inl hm)
  | some b =>
    have hne' : m ≠ ⟨e.proc, b⟩ := by
      intro heq
      apply hne
      cases m
      cases heq
      exact AsyncStep.ext rfl hmsg
    exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne hne').mpr hm))

/-- An enabled step `e` stays enabled across any different step `e' ≠ e`. -/
theorem tr_enabled_of_ne [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {c c' : AsyncConfig P M W} {e e' : AsyncStep P M}
    (he : Enabled e c) (hne : e' ≠ e) (htr : A.lts.Tr c e' c') : Enabled e c' := by
  intro m hm
  have hne' : e' ≠ ⟨e.proc, some m⟩ := by
    intro heq
    apply hne
    rw [heq]
    exact AsyncStep.ext rfl hm.symm
  exact tr_mem_msgs_of_ne (he m hm) hne' htr

/-- An enabled step `e` stays enabled across any finite execution not containing `e`. -/
theorem mTr_enabled_of_notMem [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {c c' : AsyncConfig P M W} {xs : List (AsyncStep P M)} {e : AsyncStep P M}
    (he : Enabled e c) (hnot : e ∉ xs) (hmtr : A.lts.MTr c xs c') : Enabled e c' := by
  induction hmtr with
  | refl => exact he
  | stepL htr _ ih =>
    rename_i s₁ μ s₂ μs s₃ hmtr_rest
    have hne : μ ≠ e := fun h => hnot (by simp [h])
    exact ih (tr_enabled_of_ne he hne htr) fun h => hnot (List.mem_cons_of_mem _ h)

/-- Commutativity of steps by distinct processes (`Case 1` of Claims `thm:ToSNoDeli` and
`thm:2W1RNoDeli`). -/
theorem applyStep_comm [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    {c : AsyncConfig P M W} {e₁ e₂ : AsyncStep P M}
    (hproc : e₁.proc ≠ e₂.proc) (h₁ : Enabled e₁ c) (h₂ : Enabled e₂ c) :
    Enabled e₂ (A.applyStep e₁ c) ∧ Enabled e₁ (A.applyStep e₂ c) ∧
    A.applyStep e₂ (A.applyStep e₁ c) = A.applyStep e₁ (A.applyStep e₂ c) := by
  have hne₁₂ : e₁ ≠ e₂ := fun h => hproc (congrArg AsyncStep.proc h)
  have h₂' : Enabled e₂ (A.applyStep e₁ c) :=
    tr_enabled_of_ne h₂ hne₁₂ ⟨h₁, rfl⟩
  have h₁' : Enabled e₁ (A.applyStep e₂ c) :=
    tr_enabled_of_ne h₁ hne₁₂.symm ⟨h₂, rfl⟩
  refine ⟨h₂', h₁', ?_⟩
  ext1
  · dsimp only [applyStep]
    simp only [Function.update_of_ne hproc.symm, Function.update_of_ne hproc]
    cases hm₁ : e₁.msg with
    | none =>
      cases hm₂ : e₂.msg with
      | none =>
        dsimp only
        simp only [add_assoc]
        rw [add_comm (A.step e₁.proc (c.proc e₁.proc) none).2]
      | some m₂ =>
        dsimp only
        have hmem₂ : ⟨e₂.proc, m₂⟩ ∈ c.msgs := h₂ m₂ hm₂
        rw [Multiset.erase_add_left_pos _ hmem₂, add_assoc, add_assoc]
        rw [add_comm (A.step e₁.proc (c.proc e₁.proc) none).2]
    | some m₁ =>
      have hmem₁ : ⟨e₁.proc, m₁⟩ ∈ c.msgs := h₁ m₁ hm₁
      cases hm₂ : e₂.msg with
      | none =>
        dsimp only
        rw [Multiset.erase_add_left_pos _ hmem₁, add_assoc, add_assoc]
        rw [add_comm (A.step e₁.proc (c.proc e₁.proc) (some m₁)).2]
      | some m₂ =>
        dsimp only
        have hmem₂ : ⟨e₂.proc, m₂⟩ ∈ c.msgs := h₂ m₂ hm₂
        have hmsg_ne : (⟨e₂.proc, m₂⟩ : Msg P M) ≠ ⟨e₁.proc, m₁⟩ :=
          fun h => hproc (congrArg Msg.dest h).symm
        have hmem₂' : ⟨e₂.proc, m₂⟩ ∈ c.msgs.erase ⟨e₁.proc, m₁⟩ :=
          (Multiset.mem_erase_of_ne hmsg_ne).mpr hmem₂
        have hmem₁' : ⟨e₁.proc, m₁⟩ ∈ c.msgs.erase ⟨e₂.proc, m₂⟩ :=
          (Multiset.mem_erase_of_ne hmsg_ne.symm).mpr hmem₁
        rw [Multiset.erase_add_left_pos _ hmem₂', Multiset.erase_add_left_pos _ hmem₁',
          Multiset.erase_comm, add_assoc, add_assoc]
        rw [add_comm (A.step e₁.proc (c.proc e₁.proc) (some m₁)).2]
  · funext q
    dsimp only [applyStep]
    simp only [Function.update_of_ne hproc.symm, Function.update_of_ne hproc]
    by_cases hq₁ : q = e₁.proc
    · subst hq₁
      simp [Function.update_of_ne hproc]
    · by_cases hq₂ : q = e₂.proc
      · subst hq₂
        simp [Function.update_of_ne hproc.symm]
      · simp [Function.update_of_ne hq₁, Function.update_of_ne hq₂]

/-- A `p`-free finite execution commutes with any enabled step `e` of process `p`
(`Case 2` of Claims `thm:ToSNoDeli` and `thm:2W1RNoDeli`). -/
theorem mTr_comm_step [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {c c' : AsyncConfig P M W} {xs : List (AsyncStep P M)} {e : AsyncStep P M}
    (he : Enabled e c) (hfree : ∀ s ∈ xs, s.proc ≠ e.proc)
    (hmtr : A.lts.MTr c xs c') :
    Enabled e c' ∧ A.lts.MTr (A.applyStep e c) xs (A.applyStep e c') := by
  induction hmtr with
  | refl => exact ⟨he, LTS.MTr.refl⟩
  | stepL htr _ ih =>
    rename_i s₁ μ s₂ μs s₃ hmtr_rest
    have hne : μ.proc ≠ e.proc := hfree μ List.mem_cons_self
    obtain ⟨hμ_en, rfl⟩ := htr
    obtain ⟨hμ_en', he_en', hcomm⟩ := A.applyStep_comm hne.symm he hμ_en
    obtain ⟨he_end, hmtr'⟩ := ih he_en' (fun s hs => hfree s (List.mem_cons_of_mem _ hs))
    refine ⟨he_end, LTS.MTr.stepL ⟨hμ_en', ?_⟩ hmtr'⟩
    exact hcomm.symm

/-! ### Fair round-robin infinite execution builder -/

private def drainMsgs [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (c : AsyncConfig P M W) : List (Msg P M) → List (AsyncStep P M) × AsyncConfig P M W
  | [] => ([], c)
  | m :: ms =>
    let e : AsyncStep P M := ⟨m.dest, some m.body⟩
    let r := A.drainMsgs (A.applyStep e c) ms
    (e :: r.1, r.2)

private lemma drainMsgs_spec [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    {ps : Finset P} (c : AsyncConfig P M W) (ms : List (Msg P M))
    (hle : Multiset.ofList ms ≤ c.msgs) (hdest : ∀ m ∈ ms, m.dest ∈ ps) :
    A.lts.MTr c (A.drainMsgs c ms).1 (A.drainMsgs c ms).2 ∧
    (A.drainMsgs c ms).1 = ms.map (fun m => ⟨m.dest, some m.body⟩) ∧
    ∀ e ∈ (A.drainMsgs c ms).1, e.proc ∈ ps := by
  induction ms generalizing c with
  | nil => exact ⟨LTS.MTr.refl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons m ms ih =>
    have hcons : m ::ₘ Multiset.ofList ms ≤ c.msgs := by simpa using hle
    have hmem : m ∈ c.msgs := Multiset.mem_of_le hcons (Multiset.mem_cons_self m _)
    let e : AsyncStep P M := ⟨m.dest, some m.body⟩
    have he_en : Enabled e c := fun b hb => by
      cases hb
      exact hmem
    have hle' : Multiset.ofList ms ≤ (A.applyStep e c).msgs := by
      dsimp only [applyStep, e]
      exact le_trans (by simpa using Multiset.erase_le_erase m hcons) (Multiset.le_add_right _ _)
    obtain ⟨hmtr, hmap, hprocs⟩ := ih (A.applyStep e c) hle'
      (fun x hx => hdest x (List.mem_cons_of_mem _ hx))
    refine ⟨LTS.MTr.stepL ⟨he_en, rfl⟩ hmtr, by simp [drainMsgs, e, hmap], ?_⟩
    intro x hx
    simp only [drainMsgs, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hdest m List.mem_cons_self
    · exact hprocs x hx'

private def nullSteps [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (c : AsyncConfig P M W) : List P → List (AsyncStep P M) × AsyncConfig P M W
  | [] => ([], c)
  | p :: qs =>
    let e : AsyncStep P M := ⟨p, none⟩
    let r := A.nullSteps (A.applyStep e c) qs
    (e :: r.1, r.2)

private lemma nullSteps_spec [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    {ps : Finset P} (c : AsyncConfig P M W) (qs : List P) (hq : ∀ p ∈ qs, p ∈ ps) :
    A.lts.MTr c (A.nullSteps c qs).1 (A.nullSteps c qs).2 ∧
    (A.nullSteps c qs).1 = qs.map (fun p => ⟨p, none⟩) ∧
    ∀ e ∈ (A.nullSteps c qs).1, e.proc ∈ ps := by
  induction qs generalizing c with
  | nil => exact ⟨LTS.MTr.refl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons p qs ih =>
    let e : AsyncStep P M := ⟨p, none⟩
    obtain ⟨hmtr, hmap, hprocs⟩ := ih (A.applyStep e c)
      (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    refine ⟨LTS.MTr.stepL ⟨enabled_none p c, rfl⟩ hmtr, by simp [nullSteps, e, hmap], ?_⟩
    intro x hx
    simp only [nullSteps, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hq p List.mem_cons_self
    · exact hprocs x hx'

private noncomputable def fairRound [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (ps : Finset P) (c : AsyncConfig P M W) : List (AsyncStep P M) × AsyncConfig P M W :=
  let ms := (c.msgs.filter fun m => m.dest ∈ ps).toList
  let r₁ := A.drainMsgs c ms
  let r₂ := A.nullSteps r₁.2 ps.toList
  (r₁.1 ++ r₂.1, r₂.2)

private lemma fairRound_spec [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    {ps : Finset P} (hne : ps.Nonempty) (c : AsyncConfig P M W) :
    let r := A.fairRound ps c
    A.lts.MTr c r.1 r.2 ∧ 0 < r.1.length ∧
    (∀ e ∈ r.1, e.proc ∈ ps) ∧
    (∀ p ∈ ps, ∃ e ∈ r.1, e.proc = p) ∧
    (∀ m ∈ c.msgs, m.dest ∈ ps → ⟨m.dest, some m.body⟩ ∈ r.1) := by
  dsimp only [fairRound]
  let ms := (c.msgs.filter fun m => m.dest ∈ ps).toList
  have hle : Multiset.ofList ms ≤ c.msgs := by
    simp only [ms, Multiset.coe_toList]
    exact Multiset.filter_le _ _
  have hdest : ∀ m ∈ ms, m.dest ∈ ps := by
    intro m hm
    have hmem : m ∈ c.msgs.filter fun m => m.dest ∈ ps := Multiset.mem_toList.mp hm
    exact (Multiset.mem_filter.mp hmem).2
  obtain ⟨hmtr₁, hmap₁, hprocs₁⟩ := A.drainMsgs_spec c ms hle hdest
  obtain ⟨hmtr₂, hmap₂, hprocs₂⟩ := A.nullSteps_spec (A.drainMsgs c ms).2 ps.toList
    (fun p hp => Finset.mem_toList.mp hp)
  refine ⟨LTS.MTr.comp A.lts hmtr₁ hmtr₂, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p₀, hp₀⟩ := hne
    have hmem : ⟨p₀, none⟩ ∈ (A.nullSteps (A.drainMsgs c ms).2 ps.toList).1 := by
      rw [hmap₂]
      exact List.mem_map.mpr ⟨p₀, Finset.mem_toList.mpr hp₀, rfl⟩
    have hpos : 0 < (A.nullSteps (A.drainMsgs c ms).2 ps.toList).1.length :=
      List.length_pos_of_mem hmem
    dsimp only [ms] at hpos
    simp only [List.length_append]
    omega
  · intro e he
    rcases List.mem_append.mp he with h₁ | h₂
    · exact hprocs₁ e h₁
    · exact hprocs₂ e h₂
  · intro p hp
    refine ⟨⟨p, none⟩, List.mem_append.mpr (Or.inr ?_), rfl⟩
    rw [hmap₂]
    exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
  · intro m hm hmp
    refine List.mem_append.mpr (Or.inl ?_)
    rw [hmap₁]
    have hms : m ∈ ms := Multiset.mem_toList.mpr (Multiset.mem_filter.mpr ⟨hm, hmp⟩)
    exact List.mem_map.mpr ⟨m, hms, rfl⟩

private noncomputable def fairIter [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (ps : Finset P) (c₀ : AsyncConfig P M W) : ℕ → List (AsyncStep P M) × AsyncConfig P M W
  | 0 => ([], c₀)
  | k + 1 => A.fairRound ps (A.fairIter ps c₀ k).2

/-- Given any starting configuration `c₀` and nonempty finite set of active processes `ps`,
there exists an infinite execution starting from `c₀` in which only processes in `ps` take steps,
every process in `ps` takes infinitely many steps, and every message addressed to a process in `ps`
is eventually delivered. -/
theorem exists_fair_exec_on [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    {ps : Finset P} (hne : ps.Nonempty) (c₀ : AsyncConfig P M W) :
    ∃ (ss : ωSequence (AsyncConfig P M W)) (xs : ωSequence (AsyncStep P M)),
      ss 0 = c₀ ∧ A.lts.OmegaExecution ss xs ∧
      (∀ i, (xs i).proc ∈ ps) ∧
      (∀ p ∈ ps, AsyncCorrect p xs) ∧
      AsyncReliable ss xs := by
  have ⟨p₀, _⟩ := hne
  have : Inhabited (AsyncStep P M) := ⟨⟨p₀, none⟩⟩
  let ts : ωSequence (AsyncConfig P M W) := ωSequence.mk fun k => (A.fairIter ps c₀ k).2
  let xls : ωSequence (List (AsyncStep P M)) := ωSequence.mk fun k => (A.fairIter ps c₀ (k + 1)).1
  have hround : ∀ k, A.lts.MTr (ts k) (xls k) (ts (k + 1)) ∧ 0 < (xls k).length ∧
      (∀ e ∈ xls k, e.proc ∈ ps) ∧
      (∀ p ∈ ps, ∃ e ∈ xls k, e.proc = p) ∧
      (∀ m ∈ (ts k).msgs, m.dest ∈ ps → ⟨m.dest, some m.body⟩ ∈ xls k) := fun k =>
    A.fairRound_spec hne (ts k)
  obtain ⟨ss, homega, hcum⟩ :=
    LTS.OmegaExecution.flatten_mTr (fun k => (hround k).1) (fun k => (hround k).2.1)
  have hpos : ∀ k, 0 < (xls k).length := fun k => (hround k).2.1
  refine ⟨ss, xls.flatten, ?_, homega, ?_, ?_, ?_⟩
  · have h0 := hcum 0
    simp only [ωSequence.cumLen_zero] at h0
    exact h0
  · intro i
    obtain ⟨n, r, hr, hi⟩ : ∃ n r, r < (xls n).length ∧ i = xls.cumLen n + r := by
      have hmono := ωSequence.cumLen_strictMono hpos
      have hlb := Nat.segment_lower_bound hmono ωSequence.cumLen_zero i
      have hub := Nat.segment_upper_bound hmono ωSequence.cumLen_zero i
      refine ⟨Nat.segment xls.cumLen i, i - xls.cumLen (Nat.segment xls.cumLen i), ?_, ?_⟩
      · have hsucc := ωSequence.cumLen_succ (ls := xls) (Nat.segment xls.cumLen i)
        omega
      · omega
    subst hi
    rw [ωSequence.flatten_get_add _ hr hpos]
    exact (hround n).2.2.1 _ (List.getElem_mem hr)
  · intro p hp k
    have hk_le : k ≤ xls.cumLen k := (ωSequence.cumLen_strictMono hpos).id_le k
    obtain ⟨e, he_mem, he_proc⟩ := (hround k).2.2.2.1 p hp
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he_mem
    refine ⟨xls.cumLen k + r, by omega, ?_⟩
    rw [ωSequence.flatten_get_add _ hr hpos]
    exact he_proc
  · intro m k hm hcorr
    have hdest : m.dest ∈ ps := by
      obtain ⟨j, _, hj⟩ := hcorr 0
      rw [← hj]
      obtain ⟨n, r, hr, hjeq⟩ : ∃ n r, r < (xls n).length ∧ j = xls.cumLen n + r := by
        have hmono := ωSequence.cumLen_strictMono hpos
        have hlb := Nat.segment_lower_bound hmono ωSequence.cumLen_zero j
        have hub := Nat.segment_upper_bound hmono ωSequence.cumLen_zero j
        refine ⟨Nat.segment xls.cumLen j, j - xls.cumLen (Nat.segment xls.cumLen j), ?_, ?_⟩
        · have hsucc := ωSequence.cumLen_succ (ls := xls) (Nat.segment xls.cumLen j)
          omega
        · omega
      subst hjeq
      rw [ωSequence.flatten_get_add _ hr hpos]
      exact (hround n).2.2.1 _ (List.getElem_mem hr)
    by_contra hnot
    push Not at hnot
    have hm_at : ∀ j, k ≤ j → m ∈ (ss j).msgs := by
      intro j hkj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      induction d with
      | zero => simpa using hm
      | succ d ih =>
        exact tr_mem_msgs_of_ne (ih (Nat.le_add_right k d))
          (hnot (k + d) (Nat.le_add_right k d)) (homega (k + d))
    have hk_le : k ≤ xls.cumLen k := (ωSequence.cumLen_strictMono hpos).id_le k
    have hm_ts : m ∈ (ts k).msgs := by
      rw [← hcum k]
      exact hm_at (xls.cumLen k) hk_le
    have hmem_seg : ⟨m.dest, some m.body⟩ ∈ xls k := (hround k).2.2.2.2 m hm_ts hdest
    obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hmem_seg
    have hhit : xls.flatten (xls.cumLen k + r) = ⟨m.dest, some m.body⟩ := by
      rw [ωSequence.flatten_get_add _ hr hpos]
      exact hr_eq
    exact hnot (xls.cumLen k + r) (by omega) hhit

/-! ### Valence, bivalence, and FLP bivalency step -/

/-- Configuration `c` is `v`-valent with respect to `outcome` if no finite history applicable to
`c` reaches a configuration with outcome `!v`. -/
@[expose]
def IsValent [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (outcome : AsyncConfig P M W → Option Bool) (c : AsyncConfig P M W) (v : Bool) : Prop :=
  ∀ xs c', A.lts.MTr c xs c' → outcome c' ≠ some (!v)

/-- Negation of `IsValent`: not being `v`-valent yields a finite run reaching outcome `!v`. -/
theorem not_isValent_iff [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool} {c : AsyncConfig P M W} {v : Bool} :
    ¬ A.IsValent outcome c v ↔ ∃ xs c', A.lts.MTr c xs c' ∧ outcome c' = some (!v) := by
  unfold IsValent
  push Not
  rfl

/-- Configuration `c` is bivalent if it is neither `0`-valent nor `1`-valent. -/
@[expose]
def IsBivalent [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (outcome : AsyncConfig P M W → Option Bool) (c : AsyncConfig P M W) : Prop :=
  ¬ A.IsValent outcome c false ∧ ¬ A.IsValent outcome c true

/-- Configuration `c` is univalent if it is `v`-valent for exactly one `v : Bool`. -/
@[expose]
def IsUnivalent [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (outcome : AsyncConfig P M W → Option Bool) (c : AsyncConfig P M W) : Prop :=
  (A.IsValent outcome c false ∧ ¬ A.IsValent outcome c true) ∨
  (A.IsValent outcome c true ∧ ¬ A.IsValent outcome c false)

/-- Set `C_{-e}` of configurations reachable from `c` without applying step `e`. -/
@[expose]
def ReachWithout [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (c : AsyncConfig P M W) (e : AsyncStep P M) (E : AsyncConfig P M W) : Prop :=
  ∃ xs, e ∉ xs ∧ A.lts.MTr c xs E

/-- Set `D = e(C_{-e})` of configurations obtained by applying `e` to a configuration in `C_{-e}`.
-/
@[expose]
def IsInD [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (c : AsyncConfig P M W) (e : AsyncStep P M) (E' : AsyncConfig P M W) : Prop :=
  ∃ E, A.ReachWithout c e E ∧ A.lts.Tr E e E'

/-- Valence is preserved forward along reachability. -/
theorem isValent_of_mTr [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool} {c c' : AsyncConfig P M W}
    {xs : List (AsyncStep P M)} {v : Bool}
    (hval : A.IsValent outcome c v) (hmtr : A.lts.MTr c xs c') :
    A.IsValent outcome c' v :=
  fun ys c'' hys => hval (xs ++ ys) c'' (LTS.MTr.comp A.lts hmtr hys)

/-- Bivalence propagates backward along reachability. -/
theorem isBivalent_of_mTr [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool} {c c' : AsyncConfig P M W}
    {xs : List (AsyncStep P M)}
    (hmtr : A.lts.MTr c xs c') (hbi : A.IsBivalent outcome c') :
    A.IsBivalent outcome c :=
  ⟨fun h0 => hbi.1 (isValent_of_mTr h0 hmtr), fun h1 => hbi.2 (isValent_of_mTr h1 hmtr)⟩

/-- If `outcome` is stable once decided (`some v`), then `outcome c = some v` implies
`c` is `v`-valent (generalizes Observations `obs:ToSVal` and `obs:Val`). -/
theorem isValent_of_outcome_stable [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool} {c : AsyncConfig P M W} {v : Bool}
    (hstable : ∀ {c₁ c₂ xs v'}, A.lts.MTr c₁ xs c₂ → outcome c₁ = some v' → outcome c₂ = some v')
    (hout : outcome c = some v) : A.IsValent outcome c v := by
  intro xs c' hmtr hcontra
  have h1 := hstable hmtr hout
  rw [h1] at hcontra
  cases v <;> cases hcontra

/-- If some finite history from `c` decides an outcome `some v`, then `c` cannot be both
`0`-valent and `1`-valent (generalizes Observations `obs:ToSBoV` and `obs:BoV`). -/
theorem not_both_valent_of_exists_outcome [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool} {c : AsyncConfig P M W}
    (hex : ∃ xs c' v, A.lts.MTr c xs c' ∧ outcome c' = some v) :
    ¬ (A.IsValent outcome c false ∧ A.IsValent outcome c true) := by
  rintro ⟨h0, h1⟩
  obtain ⟨xs, c', v, hmtr, hout⟩ := hex
  cases v with
  | false => exact h1 xs c' hmtr hout
  | true => exact h0 xs c' hmtr hout

/-- From a bivalent configuration `c`, for each `v : Bool`, there exists a finite history reaching
a `v`-valent configuration (generalizes Observations `obs:ToSBiV` and `obs:BiV`). -/
theorem bivalent_reaches_valent [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool} {c : AsyncConfig P M W}
    (hstable : ∀ {c₁ c₂ xs v'}, A.lts.MTr c₁ xs c₂ → outcome c₁ = some v' → outcome c₂ = some v')
    (hbi : A.IsBivalent outcome c) (v : Bool) :
    ∃ xs c', A.lts.MTr c xs c' ∧ A.IsValent outcome c' v := by
  have hnv : ¬ A.IsValent outcome c (!v) := by
    cases v
    · exact hbi.2
    · exact hbi.1
  unfold IsValent at hnv
  push Not at hnv
  obtain ⟨xs, c', hmtr, hout⟩ := hnv
  rw [Bool.not_not] at hout
  exact ⟨xs, c', hmtr, isValent_of_outcome_stable hstable hout⟩

private lemma split_first_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ pre suf, l = pre ++ a :: suf ∧ a ∉ pre := by
  classical
  induction l with
  | nil => cases h
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], xs, rfl, List.not_mem_nil⟩
    · have hmem : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hxa
        · exact h'
      obtain ⟨pre, suf, rfl, hnot⟩ := ih hmem
      refine ⟨x :: pre, suf, rfl, ?_⟩
      intro hmem'
      rcases List.mem_cons.mp hmem' with rfl | h'
      · exact hxa rfl
      · exact hnot h'

/-- Discrete intermediate value step along a path in `C_{-e}` whose `e`-images flip valence. -/
private lemma exists_adjacent_flip [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool} {c₀ c : AsyncConfig P M W} {e : AsyncStep P M}
    {u : Bool} {ys : List (AsyncStep P M)}
    (he₀ : Enabled e c₀)
    (hnot_all : ∀ E, A.ReachWithout c₀ e E → Enabled e E →
      A.IsValent outcome (A.applyStep e E) false ∨ A.IsValent outcome (A.applyStep e E) true)
    (hreach_c : A.ReachWithout c₀ e c)
    (hstart : A.IsValent outcome (A.applyStep e c) u)
    (hnot_ys : e ∉ ys)
    {c_end : AsyncConfig P M W}
    (hmtr : A.lts.MTr c ys c_end)
    (hend : A.IsValent outcome (A.applyStep e c_end) (!u))
    (hnotBoth : ∀ E, A.ReachWithout c₀ e E → Enabled e E →
      ¬ (A.IsValent outcome (A.applyStep e E) false ∧ A.IsValent outcome (A.applyStep e E) true)) :
    ∃ cDeli e', A.ReachWithout c₀ e cDeli ∧ e' ≠ e ∧ Enabled e' cDeli ∧
      A.IsValent outcome (A.applyStep e cDeli) u ∧
      A.IsValent outcome (A.applyStep e (A.applyStep e' cDeli)) (!u) := by
  induction hmtr with
  | refl =>
    rename_i s
    have he_s : Enabled e s := by
      obtain ⟨xs, hnot, hmtr_s⟩ := hreach_c
      exact mTr_enabled_of_notMem he₀ hnot hmtr_s
    have hnb := hnotBoth s hreach_c he_s
    cases u
    · exact False.elim (hnb ⟨hstart, hend⟩)
    · exact False.elim (hnb ⟨hend, hstart⟩)
  | stepL htr hmtr_rest ih =>
    rename_i s₁ μ s₂ μs s₃
    have hne : μ ≠ e := fun h => hnot_ys (by simp [h])
    have hnot_rest : e ∉ μs := fun h => hnot_ys (List.mem_cons_of_mem _ h)
    have hreach_s₂ : A.ReachWithout c₀ e s₂ := by
      obtain ⟨xs, hnot_xs, hmtr_xs⟩ := hreach_c
      refine ⟨xs ++ [μ], ?_, LTS.MTr.stepR A.lts hmtr_xs htr⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hnot_xs h1
      · exact hne (List.mem_singleton.mp h2).symm
    have he_s₂ : Enabled e s₂ := by
      obtain ⟨xs, hnot_xs, hmtr_xs⟩ := hreach_s₂
      exact mTr_enabled_of_notMem he₀ hnot_xs hmtr_xs
    have hor := hnot_all s₂ hreach_s₂ he_s₂
    have hcases : A.IsValent outcome (A.applyStep e s₂) u ∨
        A.IsValent outcome (A.applyStep e s₂) (!u) := by
      cases u
      · exact hor
      · exact hor.symm
    rcases hcases with hsame | hflip
    · exact ih hreach_s₂ hsame hnot_rest hend
    · obtain ⟨hμ_en, rfl⟩ := htr
      exact ⟨s₁, μ, hreach_c, hne, hμ_en, hstart, hflip⟩

/-- Core FLP bivalency step (shared by Claims `thm:ToSNoDeli` and `thm:2W1RNoDeli`):
if `c` is reachable and bivalent and `e` is applicable to `c`, then `D = e(C_{-e})` contains a
bivalent configuration. -/
theorem bivalent_in_D [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool}
    {completed : AsyncConfig P M W → Prop}
    (hstable : ∀ {c₁ c₂ xs v'}, A.lts.MTr c₁ xs c₂ → outcome c₁ = some v' → outcome c₂ = some v')
    (hnotBoth : ∀ c, A.Reachable c →
      ¬ (A.IsValent outcome c false ∧ A.IsValent outcome c true))
    (hnoComplete : ∀ c, A.Reachable c → A.IsBivalent outcome c → ¬ completed c)
    (hprocFree : ∀ c p, A.Reachable c →
      ∃ xs E, (∀ s ∈ xs, s.proc ≠ p) ∧ A.lts.MTr c xs E ∧ completed E)
    {c : AsyncConfig P M W} {e : AsyncStep P M}
    (hc_reach : A.Reachable c) (hc_bi : A.IsBivalent outcome c) (he : Enabled e c) :
    ∃ E', A.IsInD c e E' ∧ A.IsBivalent outcome E' := by
  by_contra hnone
  push Not at hnone
  have hval_D : ∀ E, A.ReachWithout c e E → Enabled e E →
      A.IsValent outcome (A.applyStep e E) false ∨ A.IsValent outcome (A.applyStep e E) true := by
    intro E hE heE
    have hD : A.IsInD c e (A.applyStep e E) := ⟨E, hE, heE, rfl⟩
    have hnbi := hnone (A.applyStep e E) hD
    unfold IsBivalent at hnbi
    by_cases h0 : A.IsValent outcome (A.applyStep e E) false
    · exact Or.inl h0
    · by_cases h1 : A.IsValent outcome (A.applyStep e E) true
      · exact Or.inr h1
      · exact absurd ⟨h0, h1⟩ hnbi
  have hreach_D : ∀ E, A.ReachWithout c e E → Enabled e E → A.Reachable (A.applyStep e E) := by
    intro E ⟨xs, _, hmtr⟩ heE
    exact hc_reach.trans ⟨xs ++ [e], LTS.MTr.stepR A.lts hmtr ⟨heE, rfl⟩⟩
  have hnotBoth_D : ∀ E, A.ReachWithout c e E → Enabled e E →
      ¬ (A.IsValent outcome (A.applyStep e E) false ∧
        A.IsValent outcome (A.applyStep e E) true) := fun E hE heE =>
    hnotBoth _ (hreach_D E hE heE)
  -- For each `v : Bool`, construct `G_v ∈ C_{-e}` with `e(G_v)` being `v`-valent.
  have hex_Gv : ∀ v : Bool, ∃ G, A.ReachWithout c e G ∧ A.IsValent outcome (A.applyStep e G) v := by
    intro v
    obtain ⟨xs, Ev, hmtr_Ev, hval_Ev⟩ := bivalent_reaches_valent hstable hc_bi v
    by_cases hmem : e ∈ xs
    · obtain ⟨pre, suf, rfl, hnot_pre⟩ := split_first_mem hmem
      obtain ⟨F, hpre, hcons⟩ := (LTS.MTr.append_iff A.lts).mp hmtr_Ev
      cases hcons with
      | stepL htr_e hsuf =>
        obtain ⟨heF, rfl⟩ := htr_e
        have hF : A.ReachWithout c e F := ⟨pre, hnot_pre, hpre⟩
        have hvalF := hval_D F hF heF
        refine ⟨F, hF, ?_⟩
        cases v with
        | false =>
          rcases hvalF with h0 | h1
          · exact h0
          · have hEv1 := isValent_of_mTr h1 hsuf
            exact False.elim
              (hnotBoth Ev (hc_reach.trans ⟨pre ++ e :: suf, hmtr_Ev⟩) ⟨hval_Ev, hEv1⟩)
        | true =>
          rcases hvalF with h0 | h1
          · have hEv0 := isValent_of_mTr h0 hsuf
            exact False.elim
              (hnotBoth Ev (hc_reach.trans ⟨pre ++ e :: suf, hmtr_Ev⟩) ⟨hEv0, hval_Ev⟩)
          · exact h1
    · have hEv : A.ReachWithout c e Ev := ⟨xs, hmem, hmtr_Ev⟩
      have heEv : Enabled e Ev := mTr_enabled_of_notMem he hmem hmtr_Ev
      exact ⟨Ev, hEv, isValent_of_mTr hval_Ev (LTS.MTr.single A.lts ⟨heEv, rfl⟩)⟩
  -- Pick valence `u` of `e(c)` and find adjacent flip `(cDeli, e')` along path to `G_{!u}`.
  have hc_rw : A.ReachWithout c e c := ⟨[], List.not_mem_nil, LTS.MTr.refl⟩
  obtain ⟨u, hu⟩ : ∃ u : Bool, A.IsValent outcome (A.applyStep e c) u := by
    rcases hval_D c hc_rw he with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  obtain ⟨G, ⟨ys, hnot_ys, hmtr_G⟩, hG_val⟩ := hex_Gv (!u)
  obtain ⟨cDeli, e', hcDeli_rw, he'_ne, he'_en, hval₁, hval₂⟩ :=
    exists_adjacent_flip he hval_D hc_rw hu hnot_ys hmtr_G hG_val hnotBoth_D
  have he_cDeli : Enabled e cDeli := by
    obtain ⟨zs, hnot_zs, hmtr_zs⟩ := hcDeli_rw
    exact mTr_enabled_of_notMem he hnot_zs hmtr_zs
  have hcDeli_reach : A.Reachable cDeli := by
    obtain ⟨zs, _, hmtr_zs⟩ := hcDeli_rw
    exact hc_reach.trans ⟨zs, hmtr_zs⟩
  -- Case split on whether `e` and `e'` belong to different processes or the same process.
  by_cases hproc : e.proc ≠ e'.proc
  · -- Case 1: different processes, so `e'(e(cDeli)) = e(e'(cDeli))`.
    obtain ⟨he'_en2, he_en2, hcomm⟩ := A.applyStep_comm hproc he_cDeli he'_en
    have hv1 : A.IsValent outcome (A.applyStep e' (A.applyStep e cDeli)) u :=
      isValent_of_mTr hval₁ (LTS.MTr.single A.lts ⟨he'_en2, rfl⟩)
    rw [hcomm] at hv1
    have hreach_end : A.Reachable (A.applyStep e (A.applyStep e' cDeli)) :=
      hcDeli_reach.trans ⟨[e', e],
        LTS.MTr.stepL ⟨he'_en, rfl⟩ (LTS.MTr.single A.lts ⟨he_en2, rfl⟩)⟩
    cases u
    · exact hnotBoth _ hreach_end ⟨hv1, hval₂⟩
    · exact hnotBoth _ hreach_end ⟨hval₂, hv1⟩
  · -- Case 2: same process `p = e.proc = e'.proc`.
    push Not at hproc
    obtain ⟨H_mp, E, hfree, hmtr_E, hcomp_E⟩ := hprocFree cDeli e.proc hcDeli_reach
    have hE_reach : A.Reachable E := hcDeli_reach.trans ⟨H_mp, hmtr_E⟩
    -- Commute `H_mp` with `e` to get `e(E)` is `u`-valent.
    obtain ⟨he_E, hmtr_eE⟩ := mTr_comm_step he_cDeli hfree hmtr_E
    have hval_eE : A.IsValent outcome (A.applyStep e E) u := isValent_of_mTr hval₁ hmtr_eE
    -- Commute `H_mp` with `e'` then `e` to get `e(e'(E))` is `(!u)`-valent.
    have hfree' : ∀ s ∈ H_mp, s.proc ≠ e'.proc := fun s hs => hproc ▸ hfree s hs
    obtain ⟨he'_E, hmtr_e'E⟩ := mTr_comm_step he'_en hfree' hmtr_E
    have he_after_e' : Enabled e (A.applyStep e' cDeli) :=
      tr_enabled_of_ne he_cDeli he'_ne ⟨he'_en, rfl⟩
    obtain ⟨he_e'E, hmtr_ee'E⟩ := mTr_comm_step he_after_e' hfree hmtr_e'E
    have hval_ee'E : A.IsValent outcome (A.applyStep e (A.applyStep e' E)) (!u) :=
      isValent_of_mTr hval₂ hmtr_ee'E
    -- Therefore `E` is bivalent, contradicting `hnoComplete` since `completed E`.
    have hE_bi : A.IsBivalent outcome E := by
      have hreach_eE : A.Reachable (A.applyStep e E) :=
        hE_reach.trans ⟨[e], LTS.MTr.single A.lts ⟨he_E, rfl⟩⟩
      have hreach_ee'E : A.Reachable (A.applyStep e (A.applyStep e' E)) :=
        hE_reach.trans ⟨[e', e],
          LTS.MTr.stepL ⟨he'_E, rfl⟩ (LTS.MTr.single A.lts ⟨he_e'E, rfl⟩)⟩
      constructor
      · intro hE0
        cases u with
        | false =>
          have h0 := isValent_of_mTr hE0
            (LTS.MTr.stepL ⟨he'_E, rfl⟩ (LTS.MTr.single A.lts ⟨he_e'E, rfl⟩))
          exact hnotBoth _ hreach_ee'E ⟨h0, hval_ee'E⟩
        | true =>
          have h0 := isValent_of_mTr hE0 (LTS.MTr.single A.lts ⟨he_E, rfl⟩)
          exact hnotBoth _ hreach_eE ⟨h0, hval_eE⟩
      · intro hE1
        cases u with
        | false =>
          have h1 := isValent_of_mTr hE1 (LTS.MTr.single A.lts ⟨he_E, rfl⟩)
          exact hnotBoth _ hreach_eE ⟨hval_eE, h1⟩
        | true =>
          have h1 := isValent_of_mTr hE1
            (LTS.MTr.stepL ⟨he'_E, rfl⟩ (LTS.MTr.single A.lts ⟨he_e'E, rfl⟩))
          exact hnotBoth _ hreach_ee'E ⟨hval_ee'E, h1⟩
    exact hnoComplete E hE_reach hE_bi hcomp_E

/-! ### Infinite fair bivalent execution construction (`H_bi`) -/

private noncomputable def chooseBiStep [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (outcome : AsyncConfig P M W → Option Bool)
    (hstep_bi : ∀ c e, A.Reachable c → A.IsBivalent outcome c → Enabled e c →
      ∃ xs c', A.lts.MTr c xs c' ∧ e ∈ xs ∧ A.IsBivalent outcome c')
    (c : AsyncConfig P M W) (e : AsyncStep P M) : List (AsyncStep P M) × AsyncConfig P M W :=
  by
    classical
    exact if h : A.Reachable c ∧ A.IsBivalent outcome c ∧ Enabled e c then
      let hex := hstep_bi c e h.1 h.2.1 h.2.2
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else ([], c)

private lemma chooseBiStep_spec [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool}
    (hstep_bi : ∀ c e, A.Reachable c → A.IsBivalent outcome c → Enabled e c →
      ∃ xs c', A.lts.MTr c xs c' ∧ e ∈ xs ∧ A.IsBivalent outcome c')
    {c : AsyncConfig P M W} {e : AsyncStep P M}
    (hr : A.Reachable c) (hbi : A.IsBivalent outcome c) (he : Enabled e c) :
    let r := A.chooseBiStep outcome hstep_bi c e
    A.lts.MTr c r.1 r.2 ∧ e ∈ r.1 ∧ A.Reachable r.2 ∧ A.IsBivalent outcome r.2 := by
  dsimp only [chooseBiStep]
  simp only [hr, hbi, he, and_self, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec (hstep_bi c e hr hbi he))
  exact ⟨hspec.1, hspec.2.1, hr.trans ⟨_, hspec.1⟩, hspec.2.2⟩

private noncomputable def biFoldSteps [DecidableEq P] [DecidableEq M] (A : AsyncSystem P M W)
    (outcome : AsyncConfig P M W → Option Bool)
    (hstep_bi : ∀ c e, A.Reachable c → A.IsBivalent outcome c → Enabled e c →
      ∃ xs c', A.lts.MTr c xs c' ∧ e ∈ xs ∧ A.IsBivalent outcome c')
    (c : AsyncConfig P M W) :
    List (AsyncStep P M) → List (AsyncStep P M) → List (AsyncStep P M) × AsyncConfig P M W
  | [], _ => ([], c)
  | e :: es, done =>
    if e ∈ done then
      A.biFoldSteps outcome hstep_bi c es done
    else
      let r₁ := A.chooseBiStep outcome hstep_bi c e
      let r₂ := A.biFoldSteps outcome hstep_bi r₁.2 es (done ++ r₁.1)
      (r₁.1 ++ r₂.1, r₂.2)

private lemma biFoldSteps_spec [DecidableEq P] [DecidableEq M] {A : AsyncSystem P M W}
    {outcome : AsyncConfig P M W → Option Bool}
    (hstep_bi : ∀ c e, A.Reachable c → A.IsBivalent outcome c → Enabled e c →
      ∃ xs c', A.lts.MTr c xs c' ∧ e ∈ xs ∧ A.IsBivalent outcome c')
    (c : AsyncConfig P M W) (es done : List (AsyncStep P M))
    (hr : A.Reachable c) (hbi : A.IsBivalent outcome c)
    (hen : ∀ e ∈ es, e ∉ done → Enabled e c) :
    let r := A.biFoldSteps outcome hstep_bi c es done
    A.lts.MTr c r.1 r.2 ∧ A.Reachable r.2 ∧ A.IsBivalent outcome r.2 ∧
    ∀ e ∈ es, e ∉ done → e ∈ r.1 := by
  induction es generalizing c done with
  | nil =>
    exact ⟨LTS.MTr.refl, hr, hbi, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons e es ih =>
    dsimp only [biFoldSteps]
    by_cases hdone : e ∈ done
    · simp only [hdone, ↓reduceIte]
      obtain ⟨hmtr, hr', hbi', hall⟩ := ih c done hr hbi
        (fun x hx hxnot => hen x (List.mem_cons_of_mem _ hx) hxnot)
      refine ⟨hmtr, hr', hbi', ?_⟩
      intro x hx hxnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd hdone hxnot
      · exact hall x hx' hxnot
    · simp only [hdone, ↓reduceIte]
      have he : Enabled e c := hen e List.mem_cons_self hdone
      obtain ⟨hmtr₁, he_mem₁, hr₁, hbi₁⟩ := chooseBiStep_spec hstep_bi hr hbi he
      have hen' : ∀ x ∈ es, x ∉ done ++ (A.chooseBiStep outcome hstep_bi c e).1 →
          Enabled x (A.chooseBiStep outcome hstep_bi c e).2 := by
        intro x hx hxnot
        have hx_done : x ∉ done := fun h => hxnot (List.mem_append_left _ h)
        have hx_r₁ : x ∉ (A.chooseBiStep outcome hstep_bi c e).1 :=
          fun h => hxnot (List.mem_append_right _ h)
        exact mTr_enabled_of_notMem (hen x (List.mem_cons_of_mem _ hx) hx_done) hx_r₁ hmtr₁
      obtain ⟨hmtr₂, hr₂, hbi₂, hall₂⟩ := ih _ (done ++ _) hr₁ hbi₁ hen'
      refine ⟨LTS.MTr.comp A.lts hmtr₁ hmtr₂, hr₂, hbi₂, ?_⟩
      intro x hx hxnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_append_left _ he_mem₁
      · by_cases hx_r₁ : x ∈ (A.chooseBiStep outcome hstep_bi c e).1
        · exact List.mem_append_left _ hx_r₁
        · refine List.mem_append_right _ (hall₂ x hx' ?_)
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hxnot h1
          · exact hx_r₁ h2

private noncomputable def biRound [Fintype P] [DecidableEq P] [DecidableEq M]
    (A : AsyncSystem P M W) (outcome : AsyncConfig P M W → Option Bool)
    (hstep_bi : ∀ c e, A.Reachable c → A.IsBivalent outcome c → Enabled e c →
      ∃ xs c', A.lts.MTr c xs c' ∧ e ∈ xs ∧ A.IsBivalent outcome c')
    (c : AsyncConfig P M W) : List (AsyncStep P M) × AsyncConfig P M W :=
  let targets : List (AsyncStep P M) :=
    c.msgs.toList.map (fun m => ⟨m.dest, some m.body⟩) ++
      Finset.univ.toList.map (fun p => ⟨p, none⟩)
  A.biFoldSteps outcome hstep_bi c targets []

private noncomputable def biIter [Fintype P] [DecidableEq P] [DecidableEq M]
    (A : AsyncSystem P M W) (outcome : AsyncConfig P M W → Option Bool)
    (hstep_bi : ∀ c e, A.Reachable c → A.IsBivalent outcome c → Enabled e c →
      ∃ xs c', A.lts.MTr c xs c' ∧ e ∈ xs ∧ A.IsBivalent outcome c') :
    ℕ → List (AsyncStep P M) × AsyncConfig P M W
  | 0 => ([], A.initConfig)
  | k + 1 => A.biRound outcome hstep_bi (A.biIter outcome hstep_bi k).2

/-- Given that `A.initConfig` is bivalent and every enabled step `e` from any reachable bivalent
configuration `c` can be extended to a reachable bivalent configuration in which `e` has been
applied, there exists an infinite fair execution `H_bi` starting from `A.initConfig` in which
every process is correct, every message is eventually delivered, and **every** traversed
configuration is bivalent. -/
theorem exists_fair_bivalent_exec [Finite P] [Nonempty P] [DecidableEq P] [DecidableEq M]
    (A : AsyncSystem P M W) (outcome : AsyncConfig P M W → Option Bool)
    (hinit_bi : A.IsBivalent outcome A.initConfig)
    (hstep_bi : ∀ c e, A.Reachable c → A.IsBivalent outcome c → Enabled e c →
      ∃ xs c', A.lts.MTr c xs c' ∧ e ∈ xs ∧ A.IsBivalent outcome c') :
    ∃ (ss : ωSequence (AsyncConfig P M W)) (xs : ωSequence (AsyncStep P M)),
      ss 0 = A.initConfig ∧ A.lts.OmegaExecution ss xs ∧
      (∀ p : P, AsyncCorrect p xs) ∧ AsyncReliable ss xs ∧
      ∀ i : ℕ, A.IsBivalent outcome (ss i) := by
  have _ : Fintype P := Fintype.ofFinite P
  let p₀ : P := Classical.arbitrary P
  have : Inhabited (AsyncStep P M) := ⟨⟨p₀, none⟩⟩
  let ts : ωSequence (AsyncConfig P M W) :=
    ωSequence.mk fun k => (A.biIter outcome hstep_bi k).2
  let xls : ωSequence (List (AsyncStep P M)) :=
    ωSequence.mk fun k => (A.biIter outcome hstep_bi (k + 1)).1
  have hround_step : ∀ c, A.Reachable c → A.IsBivalent outcome c →
      let r := A.biRound outcome hstep_bi c
      A.lts.MTr c r.1 r.2 ∧ A.Reachable r.2 ∧ A.IsBivalent outcome r.2 ∧
      0 < r.1.length ∧
      (∀ p : P, ⟨p, none⟩ ∈ r.1) ∧
      (∀ m ∈ c.msgs, ⟨m.dest, some m.body⟩ ∈ r.1) := by
    intro c hr hbi
    dsimp only [biRound]
    have hen : ∀ e ∈ c.msgs.toList.map (fun m => (⟨m.dest, some m.body⟩ : AsyncStep P M)) ++
        Finset.univ.toList.map (fun p => (⟨p, none⟩ : AsyncStep P M)), e ∉ ([] : List _) →
        Enabled e c := by
      intro e he _
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h1
        intro b hb
        cases hb
        exact Multiset.mem_toList.mp hm
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2
        exact enabled_none p c
    obtain ⟨hmtr, hr', hbi', hall⟩ := biFoldSteps_spec hstep_bi c _ [] hr hbi hen
    have hp_mem : ∀ p : P, ⟨p, none⟩ ∈
        (A.biFoldSteps outcome hstep_bi c
          (c.msgs.toList.map (fun m => ⟨m.dest, some m.body⟩) ++
            Finset.univ.toList.map (fun p => ⟨p, none⟩)) []).1 := by
      intro p
      refine hall ⟨p, none⟩ (List.mem_append_right _ ?_) List.not_mem_nil
      exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩
    have hm_mem : ∀ m ∈ c.msgs, ⟨m.dest, some m.body⟩ ∈
        (A.biFoldSteps outcome hstep_bi c
          (c.msgs.toList.map (fun m => ⟨m.dest, some m.body⟩) ++
            Finset.univ.toList.map (fun p => ⟨p, none⟩)) []).1 := by
      intro m hm
      refine hall ⟨m.dest, some m.body⟩ (List.mem_append_left _ ?_) List.not_mem_nil
      exact List.mem_map.mpr ⟨m, Multiset.mem_toList.mpr hm, rfl⟩
    exact ⟨hmtr, hr', hbi', List.length_pos_of_mem (hp_mem p₀), hp_mem, hm_mem⟩
  have hinv : ∀ k, A.Reachable (ts k) ∧ A.IsBivalent outcome (ts k) := by
    intro k
    induction k with
    | zero => exact ⟨A.reachable_init, hinit_bi⟩
    | succ k ih =>
      have hr := hround_step (ts k) ih.1 ih.2
      exact ⟨hr.2.1, hr.2.2.1⟩
  have hseg : ∀ k, A.lts.MTr (ts k) (xls k) (ts (k + 1)) ∧ 0 < (xls k).length ∧
      (∀ p : P, ⟨p, none⟩ ∈ xls k) ∧
      (∀ m ∈ (ts k).msgs, ⟨m.dest, some m.body⟩ ∈ xls k) := fun k => by
    have hr := hround_step (ts k) (hinv k).1 (hinv k).2
    exact ⟨hr.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  have hpos : ∀ k, 0 < (xls k).length := fun k => (hseg k).2.1
  obtain ⟨ss, homega, hcum⟩ :=
    LTS.OmegaExecution.flatten_mTr (fun k => (hseg k).1) hpos
  refine ⟨ss, xls.flatten, ?_, homega, ?_, ?_, ?_⟩
  · have h0 := hcum 0
    simp only [ωSequence.cumLen_zero] at h0
    exact h0
  · intro p k
    have hk_le : k ≤ xls.cumLen k := (ωSequence.cumLen_strictMono hpos).id_le k
    obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem ((hseg k).2.2.1 p)
    refine ⟨xls.cumLen k + r, by omega, ?_⟩
    rw [ωSequence.flatten_get_add _ hr hpos, hr_eq]
  · intro m k hm _
    by_contra hnot
    push Not at hnot
    have hm_at : ∀ j, k ≤ j → m ∈ (ss j).msgs := by
      intro j hkj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      induction d with
      | zero => simpa using hm
      | succ d ih =>
        exact tr_mem_msgs_of_ne (ih (Nat.le_add_right k d))
          (hnot (k + d) (Nat.le_add_right k d)) (homega (k + d))
    have hk_le : k ≤ xls.cumLen k := (ωSequence.cumLen_strictMono hpos).id_le k
    have hm_ts : m ∈ (ts k).msgs := by
      rw [← hcum k]
      exact hm_at (xls.cumLen k) hk_le
    obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem ((hseg k).2.2.2 m hm_ts)
    have hhit : xls.flatten (xls.cumLen k + r) = ⟨m.dest, some m.body⟩ := by
      rw [ωSequence.flatten_get_add _ hr hpos, hr_eq]
    exact hnot (xls.cumLen k + r) (by omega) hhit
  · intro i
    have hi_le : i ≤ xls.cumLen i := (ωSequence.cumLen_strictMono hpos).id_le i
    have hmtr : A.lts.MTr (ss i) (xls.flatten.extract i (xls.cumLen i)) (ss (xls.cumLen i)) :=
      homega.extract_mTr hi_le
    rw [hcum i] at hmtr
    exact isBivalent_of_mTr hmtr (hinv i).2

end AsyncSystem

end Papers.arxiv_2108_01651
