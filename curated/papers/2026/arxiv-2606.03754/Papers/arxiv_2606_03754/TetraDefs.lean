module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández-Pinto, Manuel Bravo,
   Gregory Chockler, Alexey Gotsman, "Fast TetraBFT: Optimizing Latency Where It Matters",
   arXiv:2606.03754, https://arxiv.org/abs/2606.03754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.AsyncByzantine.Basic
public import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
import Mathlib.Tactic.Simps.Basic

/-!
# Quorum Helpers, Bounded-Memory Store, and Original TetraBFT Definitions

This module defines threshold quorum helpers (`n ≥ 3f + 1`), wire message types, bounded-memory
local buffers (§4.1), auxiliary safety predicates (Figure 2, `alg:tetra_aux`), and the operational
state-transition system and timed execution model (Figure 1, `alg:tetra`, §2–§3) for original
TetraBFT from *Fast TetraBFT: Optimizing Latency Where It Matters* (`arXiv:2606.03754`).
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)
open Cslib.Distributed.ByzantineQuorum (thresholdQuorums
  isThresholdDisseminationQuorumSystem_thresholdQuorums_sub)

/-! ### Threshold quorum helpers (`n ≥ 3f + 1`) -/

/-- Quorum threshold `n - f` for a system of `n = Fintype.card P` processes tolerating `f`
Byzantine faults (§2). -/
@[expose] def quorumSize (P : Type*) [Fintype P] (f : ℕ) : ℕ :=
  Fintype.card P - f

/-- Blocking set threshold `n - 2f` (at least `f + 1` when `3 * f + 1 ≤ n`). -/
@[expose] def blockingSize (P : Type*) [Fintype P] (f : ℕ) : ℕ :=
  Fintype.card P - 2 * f

theorem quorumSize_eq (P : Type*) [Fintype P] (f : ℕ) :
    quorumSize P f = Fintype.card P - f := rfl

theorem blockingSize_eq (P : Type*) [Fintype P] (f : ℕ) :
    blockingSize P f = Fintype.card P - 2 * f := rfl

/-- When `3 * f + 1 ≤ |P|` and `|F| ≤ f`, the correct processes `univ \ F` form a quorum of size
at least `n - f`. -/
theorem correct_card_ge_quorum {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {F : Finset P} (hF : F.card ≤ f) :
    quorumSize P f ≤ (Finset.univ \ F).card := by
  unfold quorumSize
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  omega

/-- Under `3 * f + 1 ≤ |P|` and `|F| ≤ f`, any two quorums of size at least `n - f` intersect in
at least one correct process (`∉ F`). -/
theorem quorum_inter_correct {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {F Q₁ Q₂ : Finset P}
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hQ₁ : quorumSize P f ≤ Q₁.card) (hQ₂ : quorumSize P f ≤ Q₂.card) :
    ∃ p ∈ Q₁ ∩ Q₂, p ∉ F := by
  apply Cslib.Distributed.PartialSynchrony.quorum_inter_notMem
  unfold quorumSize at hQ₁ hQ₂
  omega

/-- Under `3 * f + 1 ≤ |P|` and `|F| ≤ f`, any quorum of size `≥ n - f` contains at least
`n - 2f` correct processes. -/
theorem quorum_correct_card_ge_blocking {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {F Q : Finset P} (hF : F.card ≤ f) (hQ : quorumSize P f ≤ Q.card) :
    blockingSize P f ≤ (Q \ F).card := by
  unfold quorumSize blockingSize at *
  have h1 : Q.card ≤ (Q \ F).card + F.card := by
    have := Finset.card_sdiff_add_card_inter Q F
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Q) (s₂ := F))
    omega
  omega

/-- Under `3 * f + 1 ≤ |P|`, `f + 1 ≤ n - 2f`. -/
theorem f_add_one_le_blockingSize {P : Type*} [Fintype P]
    {f : ℕ} (hres : 3 * f + 1 ≤ Fintype.card P) :
    f + 1 ≤ blockingSize P f := by
  unfold blockingSize
  omega

/-- Any set of size at least `f + 1` contains a correct process (`∉ F`) when `|F| ≤ f`. -/
theorem exists_correct_of_card_ge_f_add_one {P : Type*}
    {f : ℕ} {F S : Finset P} (hF : F.card ≤ f) (hS : f + 1 ≤ S.card) :
    ∃ p ∈ S, p ∉ F := by
  classical
  have hpos : 0 < (S \ F).card := by
    have h1 : S.card ≤ (S \ F).card + F.card := by
      have := Finset.card_sdiff_add_card_inter S F
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := F))
      omega
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩

/-- Any blocking set of size at least `n - 2f` contains a correct process under `3 * f + 1 ≤ |P|`
and `|F| ≤ f`. -/
theorem blocking_has_correct {P : Type*} [Fintype P]
    {f : ℕ} {F B : Finset P}
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hB : blockingSize P f ≤ B.card) :
    ∃ p ∈ B, p ∉ F :=
  exists_correct_of_card_ge_f_add_one hF (le_trans (f_add_one_le_blockingSize hres) hB)

/-- Any quorum of size `≥ n - f` intersects any set of size `≥ f + 1`. -/
theorem quorum_inter_f_add_one {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {Q S : Finset P}
    (hQ : quorumSize P f ≤ Q.card) (hS : f + 1 ≤ S.card) :
    (Q ∩ S).Nonempty := by
  unfold quorumSize at hQ
  have hle : (Q ∪ S).card ≤ Fintype.card P := Finset.card_le_univ (Q ∪ S)
  have hadd := Finset.card_union_add_card_inter Q S
  have hpos : 0 < (Q ∩ S).card := by omega
  exact Finset.card_pos.mp hpos

/-- The threshold quorum system `thresholdQuorums P (quorumSize P f)` is an `f`-threshold
dissemination quorum system whenever `3 * f + 1 ≤ |P|`. -/
theorem thresholdQuorums_isDissemination {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} (hres : 3 * f + 1 ≤ Fintype.card P) :
    (thresholdQuorums P (quorumSize P f)).IsThresholdDisseminationQuorumSystem f :=
  isThresholdDisseminationQuorumSystem_thresholdQuorums_sub (by omega)

/-! ### Vote records, bounded-memory `VOTE2` store, and wire messages -/

/-- A `(view, val)` vote or proposal record used for `V1..V4`, `prev_V1`, `prev_V2`, and
`PROPOSE`/`VOTE1..4` payloads (Figure 1, `alg:tetra`). -/
@[ext]
structure VoteEntry (V : Type*) where
  /-- View number (`≥ 1` in TetraBFT). -/
  view : ℕ
  /-- Value voted on or proposed. -/
  val : V
  deriving @[expose] DecidableEq

/-- Payload of a `SUGGEST(view, V2, prev_V2, V3)` message (Figure 1, line `line:tetra-suggest`). -/
@[ext]
structure SuggestPayload (V : Type*) where
  /-- View number being entered. -/
  view : ℕ
  /-- Sender's latest `VOTE2` (`V2`). -/
  v2 : Option (VoteEntry V)
  /-- Sender's latest `VOTE2` for a distinct value (`prev_V2`). -/
  prevV2 : Option (VoteEntry V)
  /-- Sender's latest `VOTE3` (`V3`). -/
  v3 : Option (VoteEntry V)
  deriving @[expose] DecidableEq

/-- Payload of a `PROOF(view, V1, prev_V1, V4)` message (Figure 1, line `line:tetra-proof`). -/
@[ext]
structure ProofPayload (V : Type*) where
  /-- View number being entered. -/
  view : ℕ
  /-- Sender's latest `VOTE1` (`V1`). -/
  v1 : Option (VoteEntry V)
  /-- Sender's latest `VOTE1` for a distinct value (`prev_V1`). -/
  prevV1 : Option (VoteEntry V)
  /-- Sender's latest `VOTE4` (`V4`). -/
  v4 : Option (VoteEntry V)
  deriving @[expose] DecidableEq

/-- Bounded-memory per-sender retention of the two latest `VOTE2` records cast for distinct values
(§4.1, "Ensuring Bounded Memory"). -/
@[ext]
structure TwoLatestVote2 (V : Type*) where
  /-- Highest-view `VOTE2` received from this sender. -/
  latest : Option (VoteEntry V)
  /-- Highest-view `VOTE2` received from this sender with a value distinct from `latest`. -/
  prevDistinct : Option (VoteEntry V)
  deriving @[expose] DecidableEq

namespace TwoLatestVote2

/-- Empty two-slot `VOTE2` buffer. -/
@[expose] def empty (V : Type*) : TwoLatestVote2 V :=
  ⟨none, none⟩

/-- Invariant asserting that if both slots are populated, their values are distinct, and
`prevDistinct` is populated only when `latest` is populated. -/
@[expose] def WellFormed {V : Type*} (slot : TwoLatestVote2 V) : Prop :=
  (slot.latest = none → slot.prevDistinct = none) ∧
    ∀ a b, slot.latest = some a → slot.prevDistinct = some b → a.val ≠ b.val

/-- Membership of a `VoteEntry` in a two-slot `VOTE2` buffer. -/
@[expose] def Mem {V : Type*} (e : VoteEntry V) (slot : TwoLatestVote2 V) : Prop :=
  slot.latest = some e ∨ slot.prevDistinct = some e

/-- Whether the two-slot buffer records at least one `VOTE2` for a value different from `l`. -/
@[expose] def HasValNe {V : Type*} (slot : TwoLatestVote2 V) (l : V) : Prop :=
  ∃ e, slot.Mem e ∧ e.val ≠ l

/-- Update the two-slot buffer with a newly received `VOTE2` record `e`, retaining the two latest
records for distinct values (§4.1). -/
@[expose] def insert {V : Type*} [DecidableEq V]
    (slot : TwoLatestVote2 V) (e : VoteEntry V) : TwoLatestVote2 V :=
  match slot.latest with
  | none => ⟨some e, none⟩
  | some a =>
    if a.val = e.val then
      ⟨some (if a.view ≤ e.view then e else a), slot.prevDistinct⟩
    else if a.view ≤ e.view then
      ⟨some e, some a⟩
    else
      match slot.prevDistinct with
      | none => ⟨some a, some e⟩
      | some b => ⟨some a, some (if b.view ≤ e.view then e else b)⟩

/-- Update the two-slot buffer with an optional `VOTE2` record. -/
@[expose] def insertOpt {V : Type*} [DecidableEq V]
    (slot : TwoLatestVote2 V) : Option (VoteEntry V) → TwoLatestVote2 V
  | none => slot
  | some e => slot.insert e

@[simp] theorem insertOpt_none {V : Type*} [DecidableEq V] (slot : TwoLatestVote2 V) :
    slot.insertOpt none = slot := rfl

@[simp] theorem insertOpt_some {V : Type*} [DecidableEq V] (slot : TwoLatestVote2 V)
    (e : VoteEntry V) : slot.insertOpt (some e) = slot.insert e := rfl

/-- The empty two-slot buffer is well-formed. -/
theorem wellFormed_empty (V : Type*) : (empty V).WellFormed := by
  refine ⟨fun _ ↦ rfl, fun _ _ h _ ↦ ?_⟩
  simp [empty] at h

/-- Inserting a `VOTE2` record preserves `WellFormed`. -/
theorem wellFormed_insert {V : Type*} [DecidableEq V]
    {slot : TwoLatestVote2 V} (hwf : slot.WellFormed) (e : VoteEntry V) :
    (slot.insert e).WellFormed := by
  rcases slot with ⟨latest, prev⟩
  cases latest with
  | none =>
    refine ⟨fun h ↦ by simp [insert] at h, fun _ _ _ hb ↦ by simp [insert] at hb⟩
  | some a =>
    by_cases hval : a.val = e.val
    · refine ⟨fun h ↦ by simp [insert, hval] at h, fun x y hx hy ↦ ?_⟩
      simp only [insert, hval, ↓reduceIte, Option.some.injEq] at hx hy
      have hne := hwf.2 a y rfl hy
      split_ifs at hx
      · subst hx; exact hval ▸ hne
      · subst hx; exact hne
    · by_cases hview : a.view ≤ e.view
      · refine ⟨fun h ↦ by simp [insert, hval, hview] at h, fun x y hx hy ↦ ?_⟩
        simp only [insert, hval, hview, ↓reduceIte, Option.some.injEq] at hx hy
        subst hx hy; exact Ne.symm hval
      · cases prev with
        | none =>
          refine ⟨fun h ↦ by simp [insert, hval, hview] at h, fun x y hx hy ↦ ?_⟩
          simp only [insert, hval, hview, ↓reduceIte, Option.some.injEq] at hx hy
          subst hx hy; exact hval
        | some b =>
          refine ⟨fun h ↦ by simp [insert, hval, hview] at h, fun x y hx hy ↦ ?_⟩
          simp only [insert, hval, hview, ↓reduceIte, Option.some.injEq] at hx hy
          subst hx
          have hne := hwf.2 a b rfl rfl
          split_ifs at hy
          · subst hy; exact hval
          · subst hy; exact hne

/-- Inserting an optional `VOTE2` record preserves `WellFormed`. -/
theorem wellFormed_insertOpt {V : Type*} [DecidableEq V]
    {slot : TwoLatestVote2 V} (hwf : slot.WellFormed) (oe : Option (VoteEntry V)) :
    (slot.insertOpt oe).WellFormed := by
  cases oe with
  | none => exact hwf
  | some e => exact wellFormed_insert hwf e

/-- Every record in `slot.insert e` is either `e` or was already in `slot`. -/
theorem mem_insert_subset {V : Type*} [DecidableEq V]
    {slot : TwoLatestVote2 V} {e x : VoteEntry V} (hx : (slot.insert e).Mem x) :
    x = e ∨ slot.Mem x := by
  rcases slot with ⟨latest, prev⟩
  cases latest with
  | none =>
    simp only [Mem, insert, Option.some.injEq, reduceCtorEq, or_false] at hx
    exact Or.inl hx.symm
  | some a =>
    by_cases hval : a.val = e.val
    · simp only [Mem, insert, hval, ↓reduceIte] at hx ⊢
      rcases hx with hx | hx
      · split_ifs at hx
        · exact Or.inl (Option.some.inj hx).symm
        · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    · by_cases hview : a.view ≤ e.view
      · simp only [Mem, insert, hval, hview, ↓reduceIte, Option.some.injEq] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · cases prev with
        | none =>
          simp only [Mem, insert, hval, hview, ↓reduceIte, Option.some.injEq] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        | some b =>
          simp only [Mem, insert, hval, hview, ↓reduceIte] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inr (Or.inl hx)
          · split_ifs at hx
            · exact Or.inl (Option.some.inj hx).symm
            · exact Or.inr (Or.inr hx)

/-- Every record in `slot.insertOpt oe` is either the inserted record or was already in `slot`. -/
theorem mem_insertOpt_subset {V : Type*} [DecidableEq V]
    {slot : TwoLatestVote2 V} {oe : Option (VoteEntry V)} {x : VoteEntry V}
    (hx : (slot.insertOpt oe).Mem x) :
    oe = some x ∨ slot.Mem x := by
  cases oe with
  | none => exact Or.inr hx
  | some e =>
    rcases mem_insert_subset hx with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr hmem

/-- Bounded-memory retention (§4.1): inserting a `VOTE2` for a value `e.val ≠ l` ensures the
two-slot buffer witnesses a `VOTE2` with value `≠ l`. -/
theorem hasValNe_insert_of_ne {V : Type*} [DecidableEq V]
    {slot : TwoLatestVote2 V} (hwf : slot.WellFormed) {e : VoteEntry V} {l : V} (hne : e.val ≠ l) :
    (slot.insert e).HasValNe l := by
  rcases slot with ⟨latest, prev⟩
  cases latest with
  | none =>
    exact ⟨e, Or.inl (by simp [insert]), hne⟩
  | some a =>
    by_cases hval : a.val = e.val
    · refine ⟨if a.view ≤ e.view then e else a, Or.inl (by simp [insert, hval]), ?_⟩
      split_ifs <;> [exact hne; exact hval.symm ▸ hne]
    · by_cases hview : a.view ≤ e.view
      · exact ⟨e, Or.inl (by simp [insert, hval, hview]), hne⟩
      · by_cases ha : a.val = l
        · cases prev with
          | none =>
            exact ⟨e, Or.inr (by simp [insert, hval, hview]), hne⟩
          | some b =>
            have hb : b.val ≠ l := by rw [← ha]; exact (hwf.2 a b rfl rfl).symm
            refine ⟨if b.view ≤ e.view then e else b, Or.inr (by simp [insert, hval, hview]), ?_⟩
            split_ifs <;> [exact hne; exact hb]
        · exact ⟨a, Or.inl (by cases prev <;> simp [insert, hval, hview]), ha⟩

/-- Bounded-memory never-forget invariant (§4.1): once a well-formed two-slot buffer records a
`VOTE2` for a value different from `l`, no subsequent `VOTE2` insertion can erase that witness. -/
theorem hasValNe_insert_of_hasValNe {V : Type*} [DecidableEq V]
    {slot : TwoLatestVote2 V} (hwf : slot.WellFormed) {l : V}
    (h : slot.HasValNe l) (e : VoteEntry V) :
    (slot.insert e).HasValNe l := by
  by_cases he : e.val ≠ l
  · exact hasValNe_insert_of_ne hwf he
  · push Not at he
    rcases slot with ⟨latest, prev⟩
    cases latest with
    | none =>
      rcases h with ⟨x, hx | hx, _⟩
      · simp at hx
      · rw [hwf.1 rfl] at hx; simp at hx
    | some a =>
      by_cases hval : a.val = e.val
      · rcases h with ⟨x, hx | hx, hxl⟩
        · simp only [Option.some.injEq] at hx
          subst hx; exact absurd (hval.trans he) hxl
        · exact ⟨x, Or.inr (by simp [insert, hval, hx]), hxl⟩
      · have ha : a.val ≠ l := by rw [← he]; exact hval
        by_cases hview : a.view ≤ e.view
        · exact ⟨a, Or.inr (by simp [insert, hval, hview]), ha⟩
        · exact ⟨a, Or.inl (by cases prev <;> simp [insert, hval, hview]), ha⟩

/-- Inserting an optional `VOTE2` preserves `HasValNe`. -/
theorem hasValNe_insertOpt_of_hasValNe {V : Type*} [DecidableEq V]
    {slot : TwoLatestVote2 V} (hwf : slot.WellFormed) {l : V}
    (h : slot.HasValNe l) (oe : Option (VoteEntry V)) :
    (slot.insertOpt oe).HasValNe l := by
  cases oe with
  | none => exact h
  | some e => exact hasValNe_insert_of_hasValNe hwf h e

end TwoLatestVote2

/-- Highest-view bounded-memory buffer update (§4.1): stores `inc` when the slot is empty or
when `inc` carries a strictly higher view than the currently stored message. -/
@[expose] def updateByView {α : Type*} (getView : α → ℕ)
    (cur : Option α) (inc : α) : Option α :=
  match cur with
  | none => some inc
  | some old => if getView old < getView inc then some inc else some old

@[simp] theorem updateByView_none {α : Type*} (getView : α → ℕ) (inc : α) :
    updateByView getView none inc = some inc := rfl

@[simp] theorem updateByView_some {α : Type*} (getView : α → ℕ) (old inc : α) :
    updateByView getView (some old) inc =
      if getView old < getView inc then some inc else some old := rfl

/-- `updateByView` never decreases the stored view number. -/
theorem updateByView_view_ge {α : Type*} (getView : α → ℕ)
    {cur : Option α} {old inc res : α}
    (hcur : cur = some old) (hres : updateByView getView cur inc = some res) :
    getView old ≤ getView res := by
  subst hcur
  simp only [updateByView] at hres
  split_ifs at hres with hlt
  · cases hres; exact le_of_lt hlt
  · cases hres; exact le_rfl

/-- `updateByView` stores `inc` whenever the previous slot is empty or has a strictly smaller
view. -/
theorem updateByView_eq_some_of_lt {α : Type*} (getView : α → ℕ)
    {cur : Option α} {inc : α} (hlt : ∀ old, cur = some old → getView old < getView inc) :
    updateByView getView cur inc = some inc := by
  cases cur with
  | none => rfl
  | some old => simp [updateByView, hlt old rfl]

/-- Updating `V1`/`prev_V1` or `V2`/`prev_V2` when sending a new vote `e` (lines
`line:different-vote1` and `line:different-vote2` of Figure 1). -/
@[expose] def updatePrevVote {V : Type*} [DecidableEq V]
    (cur prev : Option (VoteEntry V)) (e : VoteEntry V) : Option (VoteEntry V) :=
  match cur with
  | none => prev
  | some old => if old.val ≠ e.val then some old else prev

@[simp] theorem updatePrevVote_none {V : Type*} [DecidableEq V]
    (prev : Option (VoteEntry V)) (e : VoteEntry V) :
    updatePrevVote none prev e = prev := rfl

@[simp] theorem updatePrevVote_some {V : Type*} [DecidableEq V]
    (old : VoteEntry V) (prev : Option (VoteEntry V)) (e : VoteEntry V) :
    updatePrevVote (some old) prev e = if old.val ≠ e.val then some old else prev := rfl

/-- Wire messages of original TetraBFT (Figure 1, `alg:tetra`). -/
inductive TetraMsg (V : Type*) where
  /-- `SUGGEST(view, V2, prev_V2, V3)` sent to `leader(view)`. -/
  | suggest (payload : SuggestPayload V)
  /-- `PROOF(view, V1, prev_V1, V4)` broadcast to all processes. -/
  | proof (payload : ProofPayload V)
  /-- `PROPOSE(view, x)` broadcast by `leader(view)`. -/
  | propose (entry : VoteEntry V)
  /-- `VOTE1(view, x)` broadcast by a follower accepting a proposal. -/
  | vote1 (entry : VoteEntry V)
  /-- `VOTE2(view, x)` broadcast after `n - f` matching `VOTE1`s. -/
  | vote2 (entry : VoteEntry V)
  /-- `VOTE3(view, x)` broadcast after `n - f` matching `VOTE2`s. -/
  | vote3 (entry : VoteEntry V)
  /-- `VOTE4(view, x)` broadcast after `n - f` matching `VOTE3`s. -/
  | vote4 (entry : VoteEntry V)
  deriving @[expose] DecidableEq

/-- Wire messages of Fast TetraBFT's view-0 fast path (Figure 3, `alg:view_0`). -/
inductive View0Msg (V : Type*) where
  /-- `FAST_PROPOSE(x)` broadcast by the initial leader. -/
  | fastPropose (val : V)
  /-- `VOTE0(x)` broadcast upon accepting `FAST_PROPOSE(x)`. -/
  | vote0 (val : V)
  /-- `COMMIT(x)` broadcast after locking `x` on `n - f` matching `VOTE0`s. -/
  | commit (val : V)
  deriving @[expose] DecidableEq

/-- Combined wire messages of Fast TetraBFT. -/
inductive FastMsg (V : Type*) where
  /-- View-0 fast-path message. -/
  | view0 (msg : View0Msg V)
  /-- TetraBFT view `≥ 1` message. -/
  | tetra (msg : TetraMsg V)
  deriving @[expose] DecidableEq

/-! ### Auxiliary safety predicates (Figure 2, `alg:tetra_aux`) -/

/-- `safe_suggest(x, v, m)` (Figure 2, line `line:safe_suggest`): holds if `v = 1`, or the
sender's latest `VOTE2` is for `x` in view `≥ v`, or its `prev_V2` has view `≥ v` and a value
distinct from its latest `VOTE2`. -/
@[expose] def safeSuggest {V : Type*} (x : V) (v : ℕ) (m : SuggestPayload V) : Prop :=
  v = 1 ∨
    (∃ e₂, m.v2 = some e₂ ∧ v ≤ e₂.view ∧ e₂.val = x) ∨
    (∃ e₂ e₂', m.v2 = some e₂ ∧ m.prevV2 = some e₂' ∧ v ≤ e₂'.view ∧ e₂'.val ≠ e₂.val)

/-- `safe_proof(x, v, m)` (Figure 2, line `line:safe_proof`): holds if `v = 1`, or the sender's
latest `VOTE1` is for `x` in view `≥ v`, or its `prev_V1` has view `≥ v` and a value distinct
from its latest `VOTE1`. -/
@[expose] def safeProof {V : Type*} (x : V) (v : ℕ) (m : ProofPayload V) : Prop :=
  v = 1 ∨
    (∃ e₁, m.v1 = some e₁ ∧ v ≤ e₁.view ∧ e₁.val = x) ∨
    (∃ e₁ e₁', m.v1 = some e₁ ∧ m.prevV1 = some e₁' ∧ v ≤ e₁'.view ∧ e₁'.val ≠ e₁.val)

/-- `blocking_safe_suggests(x, v)` over received `SUGGEST` messages of the current view `curView`
(Figure 2, line `line:block_suggests`). -/
@[expose] def blockingSafeSuggests {P V : Type*} [Fintype P]
    (f curView : ℕ) (rcvdSuggest : P → Option (SuggestPayload V)) (x : V) (v : ℕ) : Prop :=
  ∃ B : Finset P, blockingSize P f ≤ B.card ∧
    ∀ p ∈ B, ∃ m, rcvdSuggest p = some m ∧ m.view = curView ∧ safeSuggest x v m

/-- `blocking_safe_proofs(x, v)` over received `PROOF` messages of the current view `curView`
(Figure 2). -/
@[expose] def blockingSafeProofs {P V : Type*} [Fintype P]
    (f curView : ℕ) (rcvdProof : P → Option (ProofPayload V)) (x : V) (v : ℕ) : Prop :=
  ∃ B : Finset P, blockingSize P f ≤ B.card ∧
    ∀ p ∈ B, ∃ m, rcvdProof p = some m ∧ m.view = curView ∧ safeProof x v m

/-- Whether a `SUGGEST` payload for `curView` reports no `VOTE3` strictly before `curView`. -/
@[expose] def noVote3Before {V : Type*} (curView : ℕ) (m : SuggestPayload V) : Prop :=
  ∀ e₃, m.v3 = some e₃ → curView ≤ e₃.view

theorem noVote3Before_iff {V : Type*} {curView : ℕ} {m : SuggestPayload V} :
    noVote3Before curView m ↔ ∀ e₃, m.v3 = some e₃ → curView ≤ e₃.view := Iff.rfl

/-- Whether a `SUGGEST` payload reports no `VOTE3` after `v'` and no `VOTE3(v', x')` for
`x' ≠ x`. -/
@[expose] def vote3Bound {V : Type*} (v' : ℕ) (x : V) (m : SuggestPayload V) : Prop :=
  ∀ e₃, m.v3 = some e₃ → e₃.view < v' ∨ (e₃.view = v' ∧ e₃.val = x)

/-- Whether a `PROOF` payload for `curView` reports no `VOTE4` strictly before `curView`. -/
@[expose] def noVote4Before {V : Type*} (curView : ℕ) (m : ProofPayload V) : Prop :=
  ∀ e₄, m.v4 = some e₄ → curView ≤ e₄.view

/-- Whether a `PROOF` payload reports no `VOTE4` after `v'` and no `VOTE4(v', x')` for
`x' ≠ x`. -/
@[expose] def vote4Bound {V : Type*} (v' : ℕ) (x : V) (m : ProofPayload V) : Prop :=
  ∀ e₄, m.v4 = some e₄ → e₄.view < v' ∨ (e₄.view = v' ∧ e₄.val = x)

/-- Original TetraBFT `safe_val_leader(x)` (Figure 2, black code, lines 369–379). -/
@[expose] def safeValLeader {P V : Type*} [Fintype P]
    (f curView : ℕ) (rcvdSuggest : P → Option (SuggestPayload V)) (x : V) : Prop :=
  curView = 1 ∨
    (∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ p ∈ Q, ∃ m, rcvdSuggest p = some m ∧ m.view = curView ∧ noVote3Before curView m) ∨
    (∃ Q : Finset P, ∃ v' : ℕ, quorumSize P f ≤ Q.card ∧ 1 ≤ v' ∧ v' < curView ∧
      blockingSafeSuggests f curView rcvdSuggest x v' ∧
      ∀ p ∈ Q, ∃ m, rcvdSuggest p = some m ∧ m.view = curView ∧ vote3Bound v' x m)

/-- Fast TetraBFT `safe_val_leader(x)` adding the red lock check (Figure 2, line
`line:safe_leader_lock_check`). -/
@[expose] def fastSafeValLeader {P V : Type*} [Fintype P]
    (f curView : ℕ) (lock : Option V)
    (rcvdSuggest : P → Option (SuggestPayload V)) (x : V) : Prop :=
  (∀ l, lock = some l → l = x) ∧ safeValLeader f curView rcvdSuggest x

/-- Original TetraBFT `safe_val_follower(x)` (Figure 2, black code, lines 380–392). -/
@[expose] def safeValFollower {P V : Type*} [Fintype P]
    (f curView : ℕ) (rcvdProof : P → Option (ProofPayload V)) (x : V) : Prop :=
  curView = 1 ∨
    (∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ p ∈ Q, ∃ m, rcvdProof p = some m ∧ m.view = curView ∧ noVote4Before curView m) ∨
    (∃ Q : Finset P, ∃ v' : ℕ, quorumSize P f ≤ Q.card ∧ 1 ≤ v' ∧ v' < curView ∧
      (∀ p ∈ Q, ∃ m, rcvdProof p = some m ∧ m.view = curView ∧ vote4Bound v' x m) ∧
      (blockingSafeProofs f curView rcvdProof x v' ∨
        ∃ x₁ x₂ v₁ v₂, x₁ ≠ x₂ ∧ v' ≤ v₁ ∧ v₁ < v₂ ∧ v₂ < curView ∧
          blockingSafeProofs f curView rcvdProof x₁ v₁ ∧
          blockingSafeProofs f curView rcvdProof x₂ v₂))

/-- Fast TetraBFT `safe_val_follower(x)` adding the red lock check (Figure 2, line
`line:safe_follower_lock_check`). -/
@[expose] def fastSafeValFollower {P V : Type*} [Fintype P]
    (f curView : ℕ) (lock : Option V)
    (rcvdProof : P → Option (ProofPayload V)) (x : V) : Prop :=
  (∀ l, lock = some l → l = x) ∧ safeValFollower f curView rcvdProof x

/-- Whether value `x` appears inside a `SUGGEST` payload (`v2`, `prevV2`, or `v3`). -/
@[expose] def valInSuggest {V : Type*} (x : V) (m : SuggestPayload V) : Prop :=
  (∃ e, m.v2 = some e ∧ e.val = x) ∨
  (∃ e, m.prevV2 = some e ∧ e.val = x) ∨
  (∃ e, m.v3 = some e ∧ e.val = x)

/-! ### Original TetraBFT state, events, transitions, and executions -/

/-- Local bounded-memory state of a process running original TetraBFT (Figure 1, §4.1). -/
@[ext]
structure TetraProcState (P V : Type*) where
  /-- Input proposal passed to `init_tetra(x)`. -/
  val : V
  /-- Current view (`0` before the first `new_view` upcall, `≥ 1` afterwards). -/
  view : ℕ
  /-- Whether a proposal has already been broadcast as leader in `view`. -/
  proposed : Bool
  /-- Whether `VOTE1` has already been cast in `view` (`voted` flag). -/
  voted : Bool
  /-- Whether `VOTE2` has already been cast in `view`. -/
  sentVote2 : Bool
  /-- Whether `VOTE3` has already been cast in `view`. -/
  sentVote3 : Bool
  /-- Whether `VOTE4` has already been cast in `view`. -/
  sentVote4 : Bool
  /-- Whether `decide` has already fired in `view`. -/
  decidedInView : Bool
  /-- Latest `VOTE1` sent (`V1`). -/
  v1 : Option (VoteEntry V)
  /-- Previous `VOTE1` sent for a distinct value (`prev_V1`). -/
  prevV1 : Option (VoteEntry V)
  /-- Latest `VOTE2` sent (`V2`). -/
  v2 : Option (VoteEntry V)
  /-- Previous `VOTE2` sent for a distinct value (`prev_V2`). -/
  prevV2 : Option (VoteEntry V)
  /-- Latest `VOTE3` sent (`V3`). -/
  v3 : Option (VoteEntry V)
  /-- Latest `VOTE4` sent (`V4`). -/
  v4 : Option (VoteEntry V)
  /-- Highest-view `SUGGEST` received per sender. -/
  rcvdSuggest : P → Option (SuggestPayload V)
  /-- Highest-view `PROOF` received per sender. -/
  rcvdProof : P → Option (ProofPayload V)
  /-- Highest-view `PROPOSE` received per sender. -/
  rcvdPropose : P → Option (VoteEntry V)
  /-- Highest-view `VOTE1` received per sender. -/
  rcvdVote1 : P → Option (VoteEntry V)
  /-- Highest-view `VOTE2` received per sender. -/
  rcvdVote2 : P → Option (VoteEntry V)
  /-- Highest-view `VOTE3` received per sender. -/
  rcvdVote3 : P → Option (VoteEntry V)
  /-- Highest-view `VOTE4` received per sender. -/
  rcvdVote4 : P → Option (VoteEntry V)

namespace TetraProcState

/-- Initial TetraBFT local state for a process initialized with proposal `x` (Figure 1 caption). -/
@[expose, simps] def init {P V : Type*} (x : V) : TetraProcState P V where
  val := x
  view := 0
  proposed := false
  voted := false
  sentVote2 := false
  sentVote3 := false
  sentVote4 := false
  decidedInView := false
  v1 := none
  prevV1 := none
  v2 := none
  prevV2 := none
  v3 := none
  v4 := none
  rcvdSuggest := fun _ ↦ none
  rcvdProof := fun _ ↦ none
  rcvdPropose := fun _ ↦ none
  rcvdVote1 := fun _ ↦ none
  rcvdVote2 := fun _ ↦ none
  rcvdVote3 := fun _ ↦ none
  rcvdVote4 := fun _ ↦ none

/-- Receive a `TetraMsg` from sender `src` using §4.1 highest-view retention. -/
@[expose] def receiveMsg {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (msg : TetraMsg V) : TetraProcState P V :=
  match msg with
  | .suggest payload =>
    { st with
      rcvdSuggest := Function.update st.rcvdSuggest src
        (updateByView SuggestPayload.view (st.rcvdSuggest src) payload) }
  | .proof payload =>
    { st with
      rcvdProof := Function.update st.rcvdProof src
        (updateByView ProofPayload.view (st.rcvdProof src) payload) }
  | .propose entry =>
    { st with
      rcvdPropose := Function.update st.rcvdPropose src
        (updateByView VoteEntry.view (st.rcvdPropose src) entry) }
  | .vote1 entry =>
    { st with
      rcvdVote1 := Function.update st.rcvdVote1 src
        (updateByView VoteEntry.view (st.rcvdVote1 src) entry) }
  | .vote2 entry =>
    { st with
      rcvdVote2 := Function.update st.rcvdVote2 src
        (updateByView VoteEntry.view (st.rcvdVote2 src) entry) }
  | .vote3 entry =>
    { st with
      rcvdVote3 := Function.update st.rcvdVote3 src
        (updateByView VoteEntry.view (st.rcvdVote3 src) entry) }
  | .vote4 entry =>
    { st with
      rcvdVote4 := Function.update st.rcvdVote4 src
        (updateByView VoteEntry.view (st.rcvdVote4 src) entry) }

/-- Enter a new view `v` (`upon new_view(v)`, Figure 1, line `line:tetra-new-view`). -/
@[expose, simps] def enterView {P V : Type*} (st : TetraProcState P V) (v : ℕ) :
    TetraProcState P V :=
  { st with
    view := v
    proposed := false
    voted := false
    sentVote2 := false
    sentVote3 := false
    sentVote4 := false
    decidedInView := false }

/-- Record broadcasting `VOTE1(st.view, x)` (Figure 1, lines 319–322). -/
@[expose, simps] def castVote1 {P V : Type*} [DecidableEq V]
    (st : TetraProcState P V) (x : V) : TetraProcState P V :=
  let e : VoteEntry V := ⟨st.view, x⟩
  { st with
    voted := true
    prevV1 := updatePrevVote st.v1 st.prevV1 e
    v1 := some e }

/-- Record broadcasting `VOTE2(st.view, x)` (Figure 1, lines 325–328). -/
@[expose, simps] def castVote2 {P V : Type*} [DecidableEq V]
    (st : TetraProcState P V) (x : V) : TetraProcState P V :=
  let e : VoteEntry V := ⟨st.view, x⟩
  { st with
    sentVote2 := true
    prevV2 := updatePrevVote st.v2 st.prevV2 e
    v2 := some e }

/-- Record broadcasting `VOTE3(st.view, x)` (Figure 1, lines 331–332). -/
@[expose, simps] def castVote3 {P V : Type*} (st : TetraProcState P V) (x : V) :
    TetraProcState P V :=
  { st with sentVote3 := true, v3 := some ⟨st.view, x⟩ }

/-- Record broadcasting `VOTE4(st.view, x)` (Figure 1, lines 335–336). -/
@[expose, simps] def castVote4 {P V : Type*} (st : TetraProcState P V) (x : V) :
    TetraProcState P V :=
  { st with sentVote4 := true, v4 := some ⟨st.view, x⟩ }

@[simp] theorem receiveMsg_suggest {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (payload : SuggestPayload V) :
    st.receiveMsg src (.suggest payload) =
      { st with
        rcvdSuggest := Function.update st.rcvdSuggest src
          (updateByView SuggestPayload.view (st.rcvdSuggest src) payload) } := rfl

@[simp] theorem receiveMsg_proof {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (payload : ProofPayload V) :
    st.receiveMsg src (.proof payload) =
      { st with
        rcvdProof := Function.update st.rcvdProof src
          (updateByView ProofPayload.view (st.rcvdProof src) payload) } := rfl

@[simp] theorem receiveMsg_propose {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (entry : VoteEntry V) :
    st.receiveMsg src (.propose entry) =
      { st with
        rcvdPropose := Function.update st.rcvdPropose src
          (updateByView VoteEntry.view (st.rcvdPropose src) entry) } := rfl

@[simp] theorem receiveMsg_vote1 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (entry : VoteEntry V) :
    st.receiveMsg src (.vote1 entry) =
      { st with
        rcvdVote1 := Function.update st.rcvdVote1 src
          (updateByView VoteEntry.view (st.rcvdVote1 src) entry) } := rfl

@[simp] theorem receiveMsg_vote2 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (entry : VoteEntry V) :
    st.receiveMsg src (.vote2 entry) =
      { st with
        rcvdVote2 := Function.update st.rcvdVote2 src
          (updateByView VoteEntry.view (st.rcvdVote2 src) entry) } := rfl

@[simp] theorem receiveMsg_vote3 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (entry : VoteEntry V) :
    st.receiveMsg src (.vote3 entry) =
      { st with
        rcvdVote3 := Function.update st.rcvdVote3 src
          (updateByView VoteEntry.view (st.rcvdVote3 src) entry) } := rfl

@[simp] theorem receiveMsg_vote4 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (entry : VoteEntry V) :
    st.receiveMsg src (.vote4 entry) =
      { st with
        rcvdVote4 := Function.update st.rcvdVote4 src
          (updateByView VoteEntry.view (st.rcvdVote4 src) entry) } := rfl

@[simp] theorem receiveMsg_val {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) : (st.receiveMsg src m).val = st.val := by
  cases m <;> rfl

@[simp] theorem receiveMsg_view {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).view = st.view := by
  cases m <;> rfl

@[simp] theorem receiveMsg_proposed {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).proposed = st.proposed := by
  cases m <;> rfl

@[simp] theorem receiveMsg_voted {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).voted = st.voted := by
  cases m <;> rfl

@[simp] theorem receiveMsg_sentVote2 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).sentVote2 = st.sentVote2 := by
  cases m <;> rfl

@[simp] theorem receiveMsg_sentVote3 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).sentVote3 = st.sentVote3 := by
  cases m <;> rfl

@[simp] theorem receiveMsg_sentVote4 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).sentVote4 = st.sentVote4 := by
  cases m <;> rfl

@[simp] theorem receiveMsg_decidedInView {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).decidedInView = st.decidedInView := by
  cases m <;> rfl

@[simp] theorem receiveMsg_v1 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) : (st.receiveMsg src m).v1 = st.v1 := by
  cases m <;> rfl

@[simp] theorem receiveMsg_prevV1 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).prevV1 = st.prevV1 := by
  cases m <;> rfl

@[simp] theorem receiveMsg_v2 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) : (st.receiveMsg src m).v2 = st.v2 := by
  cases m <;> rfl

@[simp] theorem receiveMsg_prevV2 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveMsg src m).prevV2 = st.prevV2 := by
  cases m <;> rfl

@[simp] theorem receiveMsg_v3 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) : (st.receiveMsg src m).v3 = st.v3 := by
  cases m <;> rfl

@[simp] theorem receiveMsg_v4 {P V : Type*} [DecidableEq P]
    (st : TetraProcState P V) (src : P) (m : TetraMsg V) : (st.receiveMsg src m).v4 = st.v4 := by
  cases m <;> rfl

end TetraProcState

/-- Events of an execution of original TetraBFT. -/
inductive TetraEvent (P V : Type*) where
  /-- View synchronizer upcall `new_view(v)` at process `p`. -/
  | newView (p : P) (v : ℕ)
  /-- Point-to-point delivery of `env` (`src → dest`). -/
  | deliver (env : Envelope P (TetraMsg V))
  /-- Leader `p` broadcasts `PROPOSE(view, x)`. -/
  | propose (p : P) (x : V)
  /-- Follower `p` accepts `PROPOSE` and broadcasts `VOTE1(view, x)`. -/
  | vote1 (p : P) (x : V)
  /-- Process `p` broadcasts `VOTE2(view, x)` upon `n - f` matching `VOTE1`s. -/
  | vote2 (p : P) (x : V)
  /-- Process `p` broadcasts `VOTE3(view, x)` upon `n - f` matching `VOTE2`s. -/
  | vote3 (p : P) (x : V)
  /-- Process `p` broadcasts `VOTE4(view, x)` upon `n - f` matching `VOTE3`s. -/
  | vote4 (p : P) (x : V)
  /-- Process `p` decides `x` in its current view upon `n - f` matching `VOTE4`s. -/
  | decide (p : P) (x : V)
  /-- Idle / stutter step leaving all process states unchanged. -/
  | stutter
  deriving @[expose] DecidableEq

/-- Precondition for leader `p` to propose `x` in original TetraBFT (Figure 1, line
`line:propose-pre`). -/
@[expose] def TetraProposePre {P V : Type*} [Fintype P]
    (valid : V → Prop) (leader : ℕ → P) (f : ℕ) (p : P) (st : TetraProcState P V) (x : V) : Prop :=
  1 ≤ st.view ∧ p = leader st.view ∧ st.proposed = false ∧ valid x ∧
    (∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, ∃ m, st.rcvdSuggest s = some m ∧ m.view = st.view) ∧
    safeValLeader f st.view st.rcvdSuggest x ∧
    (x = st.val ∨ ∃ s m, st.rcvdSuggest s = some m ∧ m.view = st.view ∧ valInSuggest x m)

/-- Precondition for process `p` to send `VOTE1(view, x)` in original TetraBFT (Figure 1, line
`line:pre-vote1`). -/
@[expose] def TetraVote1Pre {P V : Type*} [Fintype P]
    (valid : V → Prop) (leader : ℕ → P) (f : ℕ) (st : TetraProcState P V) (x : V) : Prop :=
  1 ≤ st.view ∧ st.voted = false ∧ valid x ∧
    st.rcvdPropose (leader st.view) = some ⟨st.view, x⟩ ∧
    (∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, ∃ m, st.rcvdProof s = some m ∧ m.view = st.view) ∧
    safeValFollower f st.view st.rcvdProof x

/-- Precondition for process `p` to send `VOTE2(view, x)` (Figure 1, line `line:receive-vote1`). -/
@[expose] def TetraVote2Pre {P V : Type*} [Fintype P]
    (f : ℕ) (st : TetraProcState P V) (x : V) : Prop :=
  1 ≤ st.view ∧ st.sentVote2 = false ∧
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, st.rcvdVote1 s = some ⟨st.view, x⟩

/-- Precondition for process `p` to send `VOTE3(view, x)` (Figure 1). -/
@[expose] def TetraVote3Pre {P V : Type*} [Fintype P]
    (f : ℕ) (st : TetraProcState P V) (x : V) : Prop :=
  1 ≤ st.view ∧ st.sentVote3 = false ∧
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, st.rcvdVote2 s = some ⟨st.view, x⟩

/-- Precondition for process `p` to send `VOTE4(view, x)` (Figure 1, line `line:send-vote4`). -/
@[expose] def TetraVote4Pre {P V : Type*} [Fintype P]
    (f : ℕ) (st : TetraProcState P V) (x : V) : Prop :=
  1 ≤ st.view ∧ st.sentVote4 = false ∧
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, st.rcvdVote3 s = some ⟨st.view, x⟩

/-- Precondition for process `p` to decide `x` in view `st.view` (Figure 1, line
`line:tetra-decide`). -/
@[expose] def TetraDecidePre {P V : Type*} [Fintype P]
    (f : ℕ) (st : TetraProcState P V) (x : V) : Prop :=
  1 ≤ st.view ∧ st.decidedInView = false ∧
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, st.rcvdVote4 s = some ⟨st.view, x⟩

/-- Outgoing message envelopes emitted by a correct process executing a `TetraEvent`. -/
@[expose] def TetraSentAt {P V : Type*}
    (leader : ℕ → P) (procs : P → TetraProcState P V) (ev : TetraEvent P V)
    (env : Envelope P (TetraMsg V)) : Prop :=
  match ev with
  | .newView p v =>
    (env = ⟨p, leader v, .suggest ⟨v, (procs p).v2, (procs p).prevV2, (procs p).v3⟩⟩) ∨
    (env.src = p ∧ env.body = .proof ⟨v, (procs p).v1, (procs p).prevV1, (procs p).v4⟩)
  | .propose p x =>
    env.src = p ∧ env.body = .propose ⟨(procs p).view, x⟩
  | .vote1 p x =>
    env.src = p ∧ env.body = .vote1 ⟨(procs p).view, x⟩
  | .vote2 p x =>
    env.src = p ∧ env.body = .vote2 ⟨(procs p).view, x⟩
  | .vote3 p x =>
    env.src = p ∧ env.body = .vote3 ⟨(procs p).view, x⟩
  | .vote4 p x =>
    env.src = p ∧ env.body = .vote4 ⟨(procs p).view, x⟩
  | .deliver _ | .decide _ _ | .stutter => False

theorem TetraSentAt_newView {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (p : P) (v : ℕ) (env : Envelope P (TetraMsg V)) :
    TetraSentAt leader procs (.newView p v) env ↔
      (env = ⟨p, leader v, .suggest ⟨v, (procs p).v2, (procs p).prevV2, (procs p).v3⟩⟩) ∨
      (env.src = p ∧ env.body = .proof ⟨v, (procs p).v1, (procs p).prevV1, (procs p).v4⟩) :=
  Iff.rfl

theorem TetraSentAt_propose {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (p : P) (x : V) (env : Envelope P (TetraMsg V)) :
    TetraSentAt leader procs (.propose p x) env ↔
      env.src = p ∧ env.body = .propose ⟨(procs p).view, x⟩ := Iff.rfl

theorem TetraSentAt_vote1 {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (p : P) (x : V) (env : Envelope P (TetraMsg V)) :
    TetraSentAt leader procs (.vote1 p x) env ↔
      env.src = p ∧ env.body = .vote1 ⟨(procs p).view, x⟩ := Iff.rfl

theorem TetraSentAt_vote2 {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (p : P) (x : V) (env : Envelope P (TetraMsg V)) :
    TetraSentAt leader procs (.vote2 p x) env ↔
      env.src = p ∧ env.body = .vote2 ⟨(procs p).view, x⟩ := Iff.rfl

theorem TetraSentAt_vote3 {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (p : P) (x : V) (env : Envelope P (TetraMsg V)) :
    TetraSentAt leader procs (.vote3 p x) env ↔
      env.src = p ∧ env.body = .vote3 ⟨(procs p).view, x⟩ := Iff.rfl

theorem TetraSentAt_vote4 {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (p : P) (x : V) (env : Envelope P (TetraMsg V)) :
    TetraSentAt leader procs (.vote4 p x) env ↔
      env.src = p ∧ env.body = .vote4 ⟨(procs p).view, x⟩ := Iff.rfl

@[simp] theorem TetraSentAt_deliver {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (e env : Envelope P (TetraMsg V)) : TetraSentAt leader procs (.deliver e) env ↔ False := Iff.rfl

@[simp] theorem TetraSentAt_decide {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (p : P) (x : V) (env : Envelope P (TetraMsg V)) :
    TetraSentAt leader procs (.decide p x) env ↔ False := Iff.rfl

@[simp] theorem TetraSentAt_stutter {P V : Type*} (leader : ℕ → P) (procs : P → TetraProcState P V)
    (env : Envelope P (TetraMsg V)) : TetraSentAt leader procs .stutter env ↔ False := Iff.rfl

/-- Single-step state transition relation of original TetraBFT. -/
@[expose] def TetraStep {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (valid : V → Prop) (leader : ℕ → P) (f : ℕ) (F : Finset P)
    (s : P → TetraProcState P V) (ev : TetraEvent P V) (s' : P → TetraProcState P V) : Prop :=
  match ev with
  | .newView p v =>
    p ∉ F ∧ 1 ≤ v ∧ (s p).view < v ∧ s' = Function.update s p ((s p).enterView v)
  | .deliver env =>
    env.dest ∉ F ∧ s' = Function.update s env.dest ((s env.dest).receiveMsg env.src env.body)
  | .propose p x =>
    p ∉ F ∧ TetraProposePre valid leader f p (s p) x ∧
      s' = Function.update s p { s p with proposed := true }
  | .vote1 p x =>
    p ∉ F ∧ TetraVote1Pre valid leader f (s p) x ∧
      s' = Function.update s p ((s p).castVote1 x)
  | .vote2 p x =>
    p ∉ F ∧ TetraVote2Pre f (s p) x ∧
      s' = Function.update s p ((s p).castVote2 x)
  | .vote3 p x =>
    p ∉ F ∧ TetraVote3Pre f (s p) x ∧
      s' = Function.update s p ((s p).castVote3 x)
  | .vote4 p x =>
    p ∉ F ∧ TetraVote4Pre f (s p) x ∧
      s' = Function.update s p ((s p).castVote4 x)
  | .decide p x =>
    p ∉ F ∧ TetraDecidePre f (s p) x ∧
      s' = Function.update s p { s p with decidedInView := true }
  | .stutter =>
    s' = s

/-- An asynchronous timed execution of original TetraBFT (§2–§3, Figure 1). -/
structure TetraExecution {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (valid : V → Prop) (leader : ℕ → P) (f : ℕ) (F : Finset P) (initVal : P → V) where
  /-- Local state of every process before step `k`. -/
  states : ℕ → P → TetraProcState P V
  /-- Protocol event executed at step `k`. -/
  events : ℕ → TetraEvent P V
  /-- Real-time timestamp of event `k`. -/
  times : ℕ → ℝ
  /-- Every correct process starts initialized with its input proposal. -/
  init_eq : ∀ p ∉ F, states 0 p = TetraProcState.init (initVal p)
  /-- Timestamps are monotonically non-decreasing. -/
  times_mono : Monotone times
  /-- Every step follows `TetraStep`. -/
  step_valid : ∀ k, TetraStep valid leader f F (states k) (events k) (states (k + 1))
  /-- Authenticated point-to-point channels: every delivered message claiming a correct sender was
  previously emitted by that sender (§2). -/
  auth_channel : ∀ k env, events k = .deliver env → env.src ∉ F →
    ∃ j < k, TetraSentAt leader (states j) (events j) env
  /-- Zero-delay local reaction for leader proposals: if proposing is enabled after step `k`, the
  leader proposes (or leaves the view) at the same timestamp `times k`. -/
  prompt_propose : ∀ k p x, p ∉ F → TetraProposePre valid leader f p (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      ((∃ y, events k' = .propose p y) ∨ (states k' p).view ≠ (states (k + 1) p).view)
  /-- Zero-delay local reaction for `VOTE1`. -/
  prompt_vote1 : ∀ k p x, p ∉ F → TetraVote1Pre valid leader f (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      ((∃ y, events k' = .vote1 p y) ∨ (states k' p).view ≠ (states (k + 1) p).view)
  /-- Zero-delay local reaction for `VOTE2`. -/
  prompt_vote2 : ∀ k p x, p ∉ F → TetraVote2Pre f (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .vote2 p x ∨ (states k' p).view ≠ (states (k + 1) p).view)
  /-- Zero-delay local reaction for `VOTE3`. -/
  prompt_vote3 : ∀ k p x, p ∉ F → TetraVote3Pre f (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .vote3 p x ∨ (states k' p).view ≠ (states (k + 1) p).view)
  /-- Zero-delay local reaction for `VOTE4`. -/
  prompt_vote4 : ∀ k p x, p ∉ F → TetraVote4Pre f (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .vote4 p x ∨ (states k' p).view ≠ (states (k + 1) p).view)
  /-- Zero-delay local reaction for `decide`. -/
  prompt_decide : ∀ k p x, p ∉ F → TetraDecidePre f (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .decide p x ∨ (states k' p).view ≠ (states (k + 1) p).view)

/-- Process `p` decides `x` in view `v` in a `TetraExecution`. -/
@[expose] def TetraExecution.DecidedInView {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {leader : ℕ → P} {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : TetraExecution valid leader f F initVal) (p : P) (v : ℕ) (x : V) : Prop :=
  ∃ k, E.events k = .decide p x ∧ (E.states k p).view = v

/-- Process `p` decides `x` (in some view) in a `TetraExecution`. -/
@[expose] def TetraExecution.Decided {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {leader : ℕ → P} {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : TetraExecution valid leader f F initVal) (p : P) (x : V) : Prop :=
  ∃ v, E.DecidedInView p v x

/-- Partial synchrony and view-synchronizer guarantees for original TetraBFT (§2–§3). -/
structure TetraPartialSync {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {leader : ℕ → P} {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : TetraExecution valid leader f F initVal) where
  /-- Global Stabilization Time (`GST`). -/
  gst : ℝ
  /-- Post-GST message delay bound (`δ > 0`). -/
  δ : ℝ
  /-- Positivity of the delay duration `δ`. -/
  delta_pos : 0 < δ
  /-- Synchronized view threshold `𝒱 ≥ 1` entered after `GST` (§3). -/
  syncView : ℕ
  /-- `syncView` is a TetraBFT view (`≥ 1`). -/
  sync_view_pos : 1 ≤ syncView
  /-- Post-GST timely delivery: every message sent between correct processes at or after `GST`
  is delivered within `δ` (§2). -/
  timely_delivery : ∀ k env, gst ≤ E.times k → env.src ∉ F → env.dest ∉ F →
    TetraSentAt leader (E.states k) (E.events k) env →
    ∃ k' > k, E.events k' = .deliver env ∧ E.times k' ≤ E.times k + δ
  /-- View synchronizer (§3): for every view `v ≥ syncView`, there is a time `t₀ ≥ GST` by which
  all correct processes have entered `v` (at or after `GST`), and none enters a higher view until
  strictly after `t₀ + 6 * δ`. -/
  view_sync : ∀ v, syncView ≤ v → ∃ t₀, gst ≤ t₀ ∧
    (∀ p ∉ F, ∃ k, E.events k = .newView p v ∧ gst ≤ E.times k ∧ E.times k ≤ t₀) ∧
    (∀ p ∉ F, ∀ k v', E.events k = .newView p v' → v < v' → t₀ + 6 * δ < E.times k)


end Papers.arxiv_2606_03754
