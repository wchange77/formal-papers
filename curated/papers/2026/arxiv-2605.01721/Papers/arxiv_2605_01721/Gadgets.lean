module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Max von Hippel, Cristina
   Nita-Rotaru, "Automated Channel Fault Analysis with Tofu", arXiv:2605.01721,
   https://arxiv.org/abs/2605.01721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01721.Process
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Channel Fault Gadgets: Drop, Replay, Reorder, Finiteness, and Livelock Freedom

This module formalizes Section 3 and the Appendix gadget theorems from Ginesin, von Hippel, and
Nita-Rotaru, *Automated Channel Fault Analysis with Tofu* (`arXiv:2605.01721`):

* Drop gadget `D_ℓ(c)` (`def:drop`),
* Replay gadget `R_ℓ(c)` (`def:replay`),
* Reorder gadget `O_ℓ(c)` (`def:reorder`),
* Finiteness and exact state-space cardinalities (`prop:finite`),
* Livelock freedom with respect to the `done` acceptance label and strict resource ranking
  (Appendix Theorem, `main.tex:1229-1251`),
* All-permutations replay completeness and delivery soundness for `O_ℓ(c)` (`main.tex:794-798`).

## Main definitions

* `Papers.arxiv_2605_01721.DropState`, `Papers.arxiv_2605_01721.dropGadget`
* `Papers.arxiv_2605_01721.ReplayState`, `Papers.arxiv_2605_01721.replayGadget`
* `Papers.arxiv_2605_01721.ReorderState`, `Papers.arxiv_2605_01721.reorderGadget`

## Main results

* `Papers.arxiv_2605_01721.gadgets_finite`: finiteness of `D_ℓ(c)`, `R_ℓ(c)`, and `O_ℓ(c)`
  (`prop:finite`).
* `Papers.arxiv_2605_01721.card_dropState`, `Papers.arxiv_2605_01721.card_replayState`,
  `Papers.arxiv_2605_01721.card_reorderState`: exact state cardinalities.
* `Papers.arxiv_2605_01721.dropGadget_no_nonEnd_livelock`,
  `Papers.arxiv_2605_01721.replayGadget_no_nonEnd_livelock`,
  `Papers.arxiv_2605_01721.reorderGadget_no_nonEnd_livelock`: no gadget admits an infinite run
  confined to non-`End` states satisfying `G F done` (`main.tex:1229-1251`).
* `Papers.arxiv_2605_01721.dropGadget_gf_done_iff`,
  `Papers.arxiv_2605_01721.replayGadget_gf_done_iff`,
  `Papers.arxiv_2605_01721.reorderGadget_gf_done_iff`: exact `G F done` characterization.
* `Papers.arxiv_2605_01721.reorderGadget_replay_perm_reachable` and
  `Papers.arxiv_2605_01721.reorderGadget_replay_sound`: permutation completeness and exact
  message preservation of the reorder gadget.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Filter Set

/-! ### Single-Occurrence Buffer Removal (`b \ m`) -/

/-- `IsEraseOne b m b'` means `b'` is obtained from FIFO buffer `b` by removing one occurrence of
message `m` (matching `b \ m` in `def:replay` and `def:reorder`). -/
def IsEraseOne {M : Type*} (b : List M) (m : M) (b' : List M) : Prop :=
  ∃ l₁ l₂, b = l₁ ++ m :: l₂ ∧ b' = l₁ ++ l₂

namespace IsEraseOne

variable {M : Type*} {b b' : List M} {m : M}

theorem length_add_one (h : IsEraseOne b m b') : b'.length + 1 = b.length := by
  rcases h with ⟨l₁, l₂, rfl, rfl⟩
  simp [List.length_append]
  omega

theorem length_lt (h : IsEraseOne b m b') : b'.length < b.length := by
  have := h.length_add_one
  omega

theorem mem (h : IsEraseOne b m b') : m ∈ b := by
  rcases h with ⟨l₁, l₂, rfl, _⟩
  simp

theorem perm (h : IsEraseOne b m b') : b.Perm (m :: b') := by
  rcases h with ⟨l₁, l₂, rfl, rfl⟩
  exact List.perm_middle

theorem exists_of_mem (hm : m ∈ b) : ∃ b', IsEraseOne b m b' := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
  exact ⟨l₁ ++ l₂, l₁, l₂, rfl, rfl⟩

end IsEraseOne

/-! ### Drop Gadget `D_ℓ(c)` (`def:drop`) -/

/-- State space `({Main} × {0, ..., ℓ}) ∪ {End}` of the drop gadget `D_ℓ(c)` (`def:drop`). -/
inductive DropState (ℓ : ℕ) where
  /-- Main phase with remaining drop budget `n ∈ {0, ..., ℓ}`. -/
  | main (n : Fin (ℓ + 1))
  /-- Terminal break-phase state `End`. -/
  | endState
  deriving DecidableEq, Repr

/-- Equivalence `DropState ℓ ≃ Option (Fin (ℓ + 1))`. -/
def DropState.equivOption (ℓ : ℕ) : DropState ℓ ≃ Option (Fin (ℓ + 1)) where
  toFun
    | .main n => some n
    | .endState => none
  invFun
    | some n => .main n
    | none => .endState
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

instance instFintypeDropState (ℓ : ℕ) : Fintype (DropState ℓ) :=
  Fintype.ofEquiv _ (DropState.equivOption ℓ).symm

/-- Exact state count of the drop gadget: `|S(D_ℓ(c))| = ℓ + 2`. -/
theorem card_dropState (ℓ : ℕ) : Fintype.card (DropState ℓ) = ℓ + 2 := by
  rw [Fintype.card_congr (DropState.equivOption ℓ)]
  simp

/-- Transition relation of the drop gadget `D_ℓ(c)` (`def:drop`, `main.tex:548-576`). -/
@[expose] def dropTr {ChanId M : Type*} (cid : ChanId) (ℓ : ℕ) :
    DropState ℓ → Option (ChannelAction ChanId M) → DropState ℓ → Prop
  | .main n, some (.recv c _), .main n' => c = cid ∧ 0 < n.val ∧ n'.val = n.val - 1
  | .main n, some (.skip c), .main n' => c = cid ∧ n' = n
  | .main _, none, .endState => True
  | .endState, none, .endState => True
  | _, _, _ => False

/-- The drop gadget `D_ℓ(c)` as a `Process` (`def:drop`). -/
def dropGadget {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    Process PropVar (ChannelAction ChanId M) (DropState ℓ) where
  Tr := dropTr cid ℓ
  ap := {done}
  ap_finite := Set.finite_singleton done
  inputs := recvActions cid ∪ {.skip cid}
  inputs_finite := (finite_recvActions cid).union (Set.finite_singleton _)
  outputs := ∅
  outputs_finite := Set.finite_empty
  disjoint_io := disjoint_bot_right
  init := .main ⟨ℓ, Nat.lt_succ_self ℓ⟩
  tr_valid := by
    intro s a s' htr
    cases s with
    | main n =>
      cases a with
      | recv c m =>
        cases s' with
        | main n' =>
          rcases htr with ⟨rfl, _, _⟩
          exact Or.inl (Or.inl (recv_mem_recvActions c m))
        | endState => exact False.elim htr
      | skip c =>
        cases s' with
        | main n' =>
          rcases htr with ⟨rfl, _⟩
          exact Or.inl (Or.inr rfl)
        | endState => exact False.elim htr
      | send _ _ => exact False.elim htr
      | peek _ _ => exact False.elim htr
    | endState => exact False.elim htr
  label s := match s with
    | .endState => {done}
    | .main _ => ∅
  label_subset s := by cases s <;> simp

@[simp]
theorem dropGadget_ap {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).ap = {done} := by
  rfl

@[simp]
theorem dropGadget_inputs {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).inputs =
      recvActions cid ∪ {.skip cid} := by
  rfl

@[simp]
theorem dropGadget_outputs {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).outputs = ∅ := by
  rfl

@[simp]
theorem dropGadget_init {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).init = .main ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
  rfl

@[simp]
theorem dropGadget_label_main {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) (n : Fin (ℓ + 1)) :
    (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).label (.main n) = ∅ := by
  rfl

@[simp]
theorem dropGadget_label_endState {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).label .endState = {done} := by
  rfl

theorem dropGadget_tr_iff {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    (s s' : DropState ℓ) (α : Option (ChannelAction ChanId M)) :
    (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).Tr s α s' ↔ dropTr cid ℓ s α s' :=
  Iff.rfl

/-! ### Replay Gadget `R_ℓ(c)` (`def:replay`) -/

/-- State space `({Consume, Replay} × {0, ..., ℓ} × Buf_ℓ(M)) ∪ {End}` of the replay gadget
`R_ℓ(c)` (`def:replay`). -/
inductive ReplayState (ℓ : ℕ) (M : Type*) where
  /-- Consume phase with remaining observe budget `n` and local buffer `b`. -/
  | consume (n : Fin (ℓ + 1)) (b : BoundedBuf ℓ M)
  /-- Replay phase with remaining replay budget `n` and local buffer `b`. -/
  | replay (n : Fin (ℓ + 1)) (b : BoundedBuf ℓ M)
  /-- Terminal break-phase state `End`. -/
  | endState
  deriving DecidableEq, Repr

/-- Equivalence `ReplayState ℓ M ≃ Option (Bool × Fin (ℓ + 1) × BoundedBuf ℓ M)`. -/
def ReplayState.equivOption (ℓ : ℕ) (M : Type*) :
    ReplayState ℓ M ≃ Option (Bool × Fin (ℓ + 1) × BoundedBuf ℓ M) where
  toFun
    | .consume n b => some (false, n, b)
    | .replay n b => some (true, n, b)
    | .endState => none
  invFun
    | some (false, n, b) => .consume n b
    | some (true, n, b) => .replay n b
    | none => .endState
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with _ | ⟨flag, n, b⟩
    · rfl
    · cases flag <;> rfl

instance instFintypeReplayState (ℓ : ℕ) (M : Type*) [Fintype M] :
    Fintype (ReplayState ℓ M) :=
  Fintype.ofEquiv _ (ReplayState.equivOption ℓ M).symm

instance instFiniteReplayState (ℓ : ℕ) (M : Type*) [Finite M] :
    Finite (ReplayState ℓ M) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  infer_instance

/-- Exact state count of the replay gadget:
`|S(R_ℓ(c))| = 2 * (ℓ + 1) * ∑_{i=0}^ℓ |M|^i + 1`. -/
theorem card_replayState (ℓ : ℕ) (M : Type*) [Fintype M] :
    Fintype.card (ReplayState ℓ M) =
      2 * (ℓ + 1) * (∑ i ∈ Finset.range (ℓ + 1), (Fintype.card M) ^ i) + 1 := by
  rw [Fintype.card_congr (ReplayState.equivOption ℓ M)]
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    BoundedBuf.card_boundedBuf, mul_assoc]

/-- Transition relation of the replay gadget `R_ℓ(c)` (`def:replay`, `main.tex:610-682`). -/
@[expose] def replayTr {ChanId M : Type*} (cid : ChanId) (ℓ : ℕ) :
    ReplayState ℓ M → Option (ChannelAction ChanId M) → ReplayState ℓ M → Prop
  -- 1. Observe: (Consume, n, b) --c?⟨m⟩--> (Consume, n-1, b·m) for n > 1, |b| < ℓ
  | .consume n b, some (.peek c m), .consume n' b' =>
      c = cid ∧ 1 < n.val ∧ b.val.length < ℓ ∧ n'.val = n.val - 1 ∧ b'.val = b.val ++ [m]
  -- 2. Observe-then-replay: (Consume, n, b) --c?⟨m⟩--> (Replay, ℓ, b·m) for n ≥ 1, |b| < ℓ
  | .consume n b, some (.peek c m), .replay n' b' =>
      c = cid ∧ 1 ≤ n.val ∧ b.val.length < ℓ ∧ n'.val = ℓ ∧ b'.val = b.val ++ [m]
  -- 3. Begin-Replay: (Consume, 0, b) --τ--> (Replay, ℓ, b) for |b| < ℓ
  | .consume n b, none, .replay n' b' =>
      n.val = 0 ∧ b.val.length < ℓ ∧ n'.val = ℓ ∧ b' = b
  -- 4. Pass (Consume): (Consume, n, b) --skip(c)--> (Consume, n, b)
  | .consume n b, some (.skip c), .consume n' b' =>
      c = cid ∧ n' = n ∧ b' = b
  -- 5. Replay & 6. Replay-No-Delete: (Replay, n, b) --c!m--> (Replay, n-1, b\m) or (Replay, n, b)
  | .replay n b, some (.send c m), .replay n' b' =>
      c = cid ∧
        ((0 < n.val ∧ n'.val = n.val - 1 ∧ IsEraseOne b.val m b'.val) ∨
          (m ∈ b.val ∧ n' = n ∧ b' = b))
  -- 7. Discard: (Replay, n, b) --τ--> (Replay, n, b\m) for m ∈ b
  | .replay n b, none, .replay n' b' =>
      n' = n ∧ ∃ m, IsEraseOne b.val m b'.val
  -- 8. Pass (Replay): (Replay, n, b) --skip(c)--> (Replay, n, b)
  | .replay n b, some (.skip c), .replay n' b' =>
      c = cid ∧ n' = n ∧ b' = b
  -- 9. Terminate, 10. Empty-ε, 11. Empty-ℓ: (Replay, n, b) --τ--> End
  | .replay n b, none, .endState =>
      True ∨ b.val = [] ∨ n.val = 0
  -- 12. End: End --τ--> End
  | .endState, none, .endState => True
  | _, _, _ => False

/-- The replay gadget `R_ℓ(c)` as a `Process` (`def:replay`). -/
def replayGadget {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    Process PropVar (ChannelAction ChanId M) (ReplayState ℓ M) where
  Tr := replayTr cid ℓ
  ap := {done}
  ap_finite := Set.finite_singleton done
  inputs := peekActions cid ∪ {.skip cid}
  inputs_finite := (finite_peekActions cid).union (Set.finite_singleton _)
  outputs := sendActions cid
  outputs_finite := finite_sendActions cid
  disjoint_io := by
    rw [Set.disjoint_left]
    intro a ha hb
    obtain ⟨m', hm'⟩ := mem_sendActions_iff.mp hb
    rcases ha with hp | rfl
    · obtain ⟨m, hm⟩ := mem_peekActions_iff.mp hp
      rw [← hm] at hm'
      cases hm'
    · cases hm'
  init := .consume ⟨ℓ, Nat.lt_succ_self ℓ⟩ BoundedBuf.empty
  tr_valid := by
    intro s a s' htr
    cases s with
    | consume n b =>
      cases a with
      | peek c m =>
        cases s' with
        | consume _ _ =>
          rcases htr with ⟨rfl, _, _, _, _⟩
          exact Or.inl (Or.inl (peek_mem_peekActions c m))
        | replay _ _ =>
          rcases htr with ⟨rfl, _, _, _, _⟩
          exact Or.inl (Or.inl (peek_mem_peekActions c m))
        | endState => exact False.elim htr
      | skip c =>
        cases s' with
        | consume _ _ =>
          rcases htr with ⟨rfl, _, _⟩
          exact Or.inl (Or.inr rfl)
        | replay _ _ => exact False.elim htr
        | endState => exact False.elim htr
      | send _ _ => exact False.elim htr
      | recv _ _ => exact False.elim htr
    | replay n b =>
      cases a with
      | send c m =>
        cases s' with
        | replay _ _ =>
          rcases htr with ⟨rfl, _⟩
          exact Or.inr (send_mem_sendActions c m)
        | consume _ _ => exact False.elim htr
        | endState => exact False.elim htr
      | skip c =>
        cases s' with
        | replay _ _ =>
          rcases htr with ⟨rfl, _, _⟩
          exact Or.inl (Or.inr rfl)
        | consume _ _ => exact False.elim htr
        | endState => exact False.elim htr
      | recv _ _ => exact False.elim htr
      | peek _ _ => exact False.elim htr
    | endState => exact False.elim htr
  label s := match s with
    | .endState => {done}
    | .consume _ _ => ∅
    | .replay _ _ => ∅
  label_subset s := by cases s <;> simp

@[simp]
theorem replayGadget_ap {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).ap = {done} := by
  rfl

@[simp]
theorem replayGadget_inputs {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).inputs =
      peekActions cid ∪ {.skip cid} := by
  rfl

@[simp]
theorem replayGadget_outputs {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).outputs = sendActions cid := by
  rfl

@[simp]
theorem replayGadget_init {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).init =
      .consume ⟨ℓ, Nat.lt_succ_self ℓ⟩ BoundedBuf.empty := by
  rfl

theorem replayGadget_tr_iff {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    (s s' : ReplayState ℓ M) (α : Option (ChannelAction ChanId M)) :
    (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).Tr s α s' ↔
      replayTr cid ℓ s α s' :=
  Iff.rfl

/-! ### Reorder Gadget `O_ℓ(c)` (`def:reorder`) -/

/-- State space `{Init} ∪ ({Consume} × {0, ..., ℓ} × Buf_ℓ(M)) ∪ ({Replay} × Buf_ℓ(M)) ∪ {End}`
of the reorder gadget `O_ℓ(c)` (`def:reorder`). -/
inductive ReorderState (ℓ : ℕ) (M : Type*) where
  /-- Initial phase skipping an arbitrary prefix of channel traffic. -/
  | init
  /-- Consume phase intercepting `n` more messages into local buffer `b`. -/
  | consume (n : Fin (ℓ + 1)) (b : BoundedBuf ℓ M)
  /-- Replay phase emitting messages from `b` in any order. -/
  | replay (b : BoundedBuf ℓ M)
  /-- Terminal break-phase state `End`. -/
  | endState
  deriving DecidableEq, Repr

/-- Equivalence `ReorderState ℓ M ≃ (Unit ⊕ Unit) ⊕ ((Fin (ℓ + 1) ⊕ Unit) × BoundedBuf ℓ M)`. -/
def ReorderState.equivSum (ℓ : ℕ) (M : Type*) :
    ReorderState ℓ M ≃ (Unit ⊕ Unit) ⊕ ((Fin (ℓ + 1) ⊕ Unit) × BoundedBuf ℓ M) where
  toFun
    | .init => Sum.inl (Sum.inl ())
    | .endState => Sum.inl (Sum.inr ())
    | .consume n b => Sum.inr (Sum.inl n, b)
    | .replay b => Sum.inr (Sum.inr (), b)
  invFun
    | Sum.inl (Sum.inl ()) => .init
    | Sum.inl (Sum.inr ()) => .endState
    | Sum.inr (Sum.inl n, b) => .consume n b
    | Sum.inr (Sum.inr (), b) => .replay b
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with (⟨⟩ | ⟨⟩) | ⟨n | ⟨⟩, b⟩ <;> rfl

instance instFintypeReorderState (ℓ : ℕ) (M : Type*) [Fintype M] :
    Fintype (ReorderState ℓ M) :=
  Fintype.ofEquiv _ (ReorderState.equivSum ℓ M).symm

instance instFiniteReorderState (ℓ : ℕ) (M : Type*) [Finite M] :
    Finite (ReorderState ℓ M) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  infer_instance

/-- Exact state count of the reorder gadget:
`|S(O_ℓ(c))| = (ℓ + 2) * ∑_{i=0}^ℓ |M|^i + 2`. -/
theorem card_reorderState (ℓ : ℕ) (M : Type*) [Fintype M] :
    Fintype.card (ReorderState ℓ M) =
      (ℓ + 2) * (∑ i ∈ Finset.range (ℓ + 1), (Fintype.card M) ^ i) + 2 := by
  rw [Fintype.card_congr (ReorderState.equivSum ℓ M)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
    BoundedBuf.card_boundedBuf, show ℓ + 1 + 1 = ℓ + 2 by omega]
  omega

/-- Transition relation of the reorder gadget `O_ℓ(c)` (`def:reorder`, `main.tex:728-780`). -/
@[expose] def reorderTr {ChanId M : Type*} (cid : ChanId) (ℓ : ℕ) :
    ReorderState ℓ M → Option (ChannelAction ChanId M) → ReorderState ℓ M → Prop
  -- 1. Pass: Init --skip(c)--> Init
  | .init, some (.skip c), .init => c = cid
  -- 2. Begin: Init --τ--> (Consume, ℓ, ε)
  | .init, none, .consume n b => n.val = ℓ ∧ b.val = []
  -- 3. Consume: (Consume, n, b) --c?m--> (Consume, n-1, b·m) for n > 1, |b| < ℓ
  | .consume n b, some (.recv c m), .consume n' b' =>
      c = cid ∧ 1 < n.val ∧ b.val.length < ℓ ∧ n'.val = n.val - 1 ∧ b'.val = b.val ++ [m]
  -- 4. Consume-Last: (Consume, 1, b) --c?m--> (Replay, b·m) for |b| < ℓ
  | .consume n b, some (.recv c m), .replay b' =>
      c = cid ∧ n.val = 1 ∧ b.val.length < ℓ ∧ b'.val = b.val ++ [m]
  -- 5. Replay: (Replay, b) --c!m--> (Replay, b\m) for m ∈ b
  | .replay b, some (.send c m), .replay b' =>
      c = cid ∧ IsEraseOne b.val m b'.val
  -- 6. Empty: (Replay, ε) --τ--> End
  | .replay b, none, .endState => b.val = []
  -- 7. End: End --τ--> End
  | .endState, none, .endState => True
  | _, _, _ => False

/-- The reorder gadget `O_ℓ(c)` as a `Process` (`def:reorder`). -/
def reorderGadget {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    Process PropVar (ChannelAction ChanId M) (ReorderState ℓ M) where
  Tr := reorderTr cid ℓ
  ap := {done}
  ap_finite := Set.finite_singleton done
  inputs := recvActions cid ∪ {.skip cid}
  inputs_finite := (finite_recvActions cid).union (Set.finite_singleton _)
  outputs := sendActions cid
  outputs_finite := finite_sendActions cid
  disjoint_io := by
    rw [Set.disjoint_left]
    intro a ha hb
    obtain ⟨m', hm'⟩ := mem_sendActions_iff.mp hb
    rcases ha with hr | rfl
    · obtain ⟨m, hm⟩ := mem_recvActions_iff.mp hr
      rw [← hm] at hm'
      cases hm'
    · cases hm'
  init := .init
  tr_valid := by
    intro s a s' htr
    cases s with
    | init =>
      cases a with
      | skip c =>
        cases s' with
        | init => subst htr; exact Or.inl (Or.inr rfl)
        | consume _ _ | replay _ | endState => exact False.elim htr
      | send _ _ | recv _ _ | peek _ _ => exact False.elim htr
    | consume n b =>
      cases a with
      | recv c m =>
        cases s' with
        | consume _ _ =>
          rcases htr with ⟨rfl, _, _, _, _⟩
          exact Or.inl (Or.inl (recv_mem_recvActions c m))
        | replay _ =>
          rcases htr with ⟨rfl, _, _, _⟩
          exact Or.inl (Or.inl (recv_mem_recvActions c m))
        | init | endState => exact False.elim htr
      | send _ _ | peek _ _ | skip _ => exact False.elim htr
    | replay b =>
      cases a with
      | send c m =>
        cases s' with
        | replay _ =>
          rcases htr with ⟨rfl, _⟩
          exact Or.inr (send_mem_sendActions c m)
        | init | consume _ _ | endState => exact False.elim htr
      | recv _ _ | peek _ _ | skip _ => exact False.elim htr
    | endState => exact False.elim htr
  label s := match s with
    | .endState => {done}
    | .init | .consume _ _ | .replay _ => ∅
  label_subset s := by cases s <;> simp

@[simp]
theorem reorderGadget_ap {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).ap = {done} := by
  rfl

@[simp]
theorem reorderGadget_inputs {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).inputs =
      recvActions cid ∪ {.skip cid} := by
  rfl

@[simp]
theorem reorderGadget_outputs {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).outputs = sendActions cid := by
  rfl

@[simp]
theorem reorderGadget_init {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).init = .init := by
  rfl

theorem reorderGadget_tr_iff {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    (s s' : ReorderState ℓ M) (α : Option (ChannelAction ChanId M)) :
    (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).Tr s α s' ↔
      reorderTr cid ℓ s α s' :=
  Iff.rfl

/-! ### Theorem (`prop:finite`): Finiteness of All Three Gadgets -/

/-- **Theorem (`prop:finite`, Finiteness)**: for any finite message domain `M` and fault limit
`ℓ`, the state sets of `D_ℓ(c)`, `R_ℓ(c)`, and `O_ℓ(c)` are all finite. -/
theorem gadgets_finite (M : Type*) [Finite M] (ℓ : ℕ) :
    Finite (DropState ℓ) ∧ Finite (ReplayState ℓ M) ∧ Finite (ReorderState ℓ M) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### Livelock Freedom and Strict Resource Ranking (Appendix Theorem, `main.tex:1229-1251`) -/

/-- Strict resource ranking for `D_ℓ(c)`: every state-mutating transition strictly decreases
`dropRank`. -/
def dropRank {ℓ : ℕ} : DropState ℓ → ℕ
  | .endState => 0
  | .main n => n.val + 1

/-- Every transition of `D_ℓ(c)` is either a self-loop or strictly decreases `dropRank`. -/
theorem dropTr_rank_lt_or_eq {ChanId M : Type*} {cid : ChanId} {ℓ : ℕ}
    {s s' : DropState ℓ} {α : Option (ChannelAction ChanId M)}
    (htr : dropTr cid ℓ s α s') :
    dropRank s' < dropRank s ∨ s' = s := by
  cases s with
  | main n =>
    cases α with
    | none =>
      cases s' with
      | endState => left; simp [dropRank]
      | main _ => exact False.elim htr
    | some a =>
      cases a with
      | recv _ _ =>
        cases s' with
        | main n' =>
          rcases htr with ⟨_, hn, hn'⟩
          left; simp only [dropRank]; omega
        | endState => exact False.elim htr
      | skip _ =>
        cases s' with
        | main n' => right; rcases htr with ⟨_, rfl⟩; rfl
        | endState => exact False.elim htr
      | send _ _ | peek _ _ => exact False.elim htr
  | endState =>
    cases α with
    | none =>
      cases s' with
      | endState => right; rfl
      | main _ => exact False.elim htr
    | some _ => exact False.elim htr

/-- Once `D_ℓ(c)` reaches `End`, its only available transition is the `End —τ→ End` self-loop. -/
theorem dropTr_endState_iff {ChanId M : Type*} {cid : ChanId} {ℓ : ℕ}
    {α : Option (ChannelAction ChanId M)} {s' : DropState ℓ} :
    dropTr cid ℓ .endState α s' ↔ α = none ∧ s' = .endState := by
  cases α <;> cases s' <;> simp [dropTr]

/-- Strict resource ranking for `R_ℓ(c)`: every state-mutating transition strictly decreases
`replayRank`. -/
def replayRank {ℓ : ℕ} {M : Type*} : ReplayState ℓ M → ℕ
  | .endState => 0
  | .replay _ b => 1 + b.val.length
  | .consume n _ => 2 + ℓ + n.val

/-- Every transition of `R_ℓ(c)` is either a self-loop or strictly decreases `replayRank`. -/
theorem replayTr_rank_lt_or_eq {ChanId M : Type*} {cid : ChanId} {ℓ : ℕ}
    {s s' : ReplayState ℓ M} {α : Option (ChannelAction ChanId M)}
    (htr : replayTr cid ℓ s α s') :
    replayRank s' < replayRank s ∨ s' = s := by
  cases s with
  | consume n b =>
    cases α with
    | none =>
      cases s' with
      | replay n' b' =>
        rcases htr with ⟨_, hbl, _, rfl⟩
        left; simp only [replayRank]; omega
      | consume _ _ | endState => exact False.elim htr
    | some a =>
      cases a with
      | peek _ _ =>
        cases s' with
        | consume n' b' =>
          rcases htr with ⟨_, hn, _, hn', _⟩
          left; simp only [replayRank]; omega
        | replay n' b' =>
          rcases htr with ⟨_, hn, hbl, _, hb'⟩
          left; simp only [replayRank, hb', List.length_append, List.length_singleton]; omega
        | endState => exact False.elim htr
      | skip _ =>
        cases s' with
        | consume n' b' => right; rcases htr with ⟨_, rfl, rfl⟩; rfl
        | replay _ _ | endState => exact False.elim htr
      | send _ _ | recv _ _ => exact False.elim htr
  | replay n b =>
    cases α with
    | none =>
      cases s' with
      | replay n' b' =>
        rcases htr with ⟨_, m, her⟩
        left; simp only [replayRank]; have := her.length_lt; omega
      | endState => left; simp [replayRank]
      | consume _ _ => exact False.elim htr
    | some a =>
      cases a with
      | send _ _ =>
        cases s' with
        | replay n' b' =>
          rcases htr with ⟨_, ⟨_, _, her⟩ | ⟨_, rfl, rfl⟩⟩
          · left; simp only [replayRank]; have := her.length_lt; omega
          · right; rfl
        | consume _ _ | endState => exact False.elim htr
      | skip _ =>
        cases s' with
        | replay n' b' => right; rcases htr with ⟨_, rfl, rfl⟩; rfl
        | consume _ _ | endState => exact False.elim htr
      | recv _ _ | peek _ _ => exact False.elim htr
  | endState =>
    cases α with
    | none =>
      cases s' with
      | endState => right; rfl
      | consume _ _ | replay _ _ => exact False.elim htr
    | some _ => exact False.elim htr

/-- Once `R_ℓ(c)` reaches `End`, its only available transition is the `End —τ→ End` self-loop. -/
theorem replayTr_endState_iff {ChanId M : Type*} {cid : ChanId} {ℓ : ℕ}
    {α : Option (ChannelAction ChanId M)} {s' : ReplayState ℓ M} :
    replayTr cid ℓ .endState α s' ↔ α = none ∧ s' = .endState := by
  cases α <;> cases s' <;> simp [replayTr]

/-- Strict resource ranking for `O_ℓ(c)`: every state-mutating transition strictly decreases
`reorderRank`. -/
def reorderRank {ℓ : ℕ} {M : Type*} : ReorderState ℓ M → ℕ
  | .endState => 0
  | .replay b => 1 + b.val.length
  | .consume n _ => 2 + ℓ + n.val
  | .init => 3 + 2 * ℓ

/-- Every transition of `O_ℓ(c)` is either a self-loop or strictly decreases `reorderRank`. -/
theorem reorderTr_rank_lt_or_eq {ChanId M : Type*} {cid : ChanId} {ℓ : ℕ}
    {s s' : ReorderState ℓ M} {α : Option (ChannelAction ChanId M)}
    (htr : reorderTr cid ℓ s α s') :
    reorderRank s' < reorderRank s ∨ s' = s := by
  cases s with
  | init =>
    cases α with
    | none =>
      cases s' with
      | consume n _ =>
        rcases htr with ⟨hn, _⟩
        left; simp only [reorderRank]; omega
      | init | replay _ | endState => exact False.elim htr
    | some a =>
      cases a with
      | skip _ =>
        cases s' with
        | init => right; rfl
        | consume _ _ | replay _ | endState => exact False.elim htr
      | send _ _ | recv _ _ | peek _ _ => exact False.elim htr
  | consume n b =>
    cases α with
    | none => exact False.elim htr
    | some a =>
      cases a with
      | recv _ _ =>
        cases s' with
        | consume n' _ =>
          rcases htr with ⟨_, hn, _, hn', _⟩
          left; simp only [reorderRank]; omega
        | replay b' =>
          rcases htr with ⟨_, hn, hbl, hb'⟩
          left; simp only [reorderRank, hb', List.length_append, List.length_singleton]; omega
        | init | endState => exact False.elim htr
      | send _ _ | peek _ _ | skip _ => exact False.elim htr
  | replay b =>
    cases α with
    | none =>
      cases s' with
      | endState => left; simp [reorderRank]
      | init | consume _ _ | replay _ => exact False.elim htr
    | some a =>
      cases a with
      | send _ _ =>
        cases s' with
        | replay b' =>
          rcases htr with ⟨_, her⟩
          left; simp only [reorderRank]; have := her.length_lt; omega
        | init | consume _ _ | endState => exact False.elim htr
      | recv _ _ | peek _ _ | skip _ => exact False.elim htr
  | endState =>
    cases α with
    | none =>
      cases s' with
      | endState => right; rfl
      | init | consume _ _ | replay _ => exact False.elim htr
    | some _ => exact False.elim htr

/-- Once `O_ℓ(c)` reaches `End`, its only available transition is the `End —τ→ End` self-loop. -/
theorem reorderTr_endState_iff {ChanId M : Type*} {cid : ChanId} {ℓ : ℕ}
    {α : Option (ChannelAction ChanId M)} {s' : ReorderState ℓ M} :
    reorderTr cid ℓ .endState α s' ↔ α = none ∧ s' = .endState := by
  cases α <;> cases s' <;> simp [reorderTr]

/-- Generic stabilization theorem: in any transition system admitting a `ℕ`-valued ranking
function where every step either stays fixed or strictly decreases the rank, every infinite run
eventually stabilizes at a single state (ruling out any non-trivial cyclic livelock). -/
theorem eventually_const_of_rank {S L : Type*} {lts : LTS S L} (rank : S → ℕ)
    (hstep : ∀ s α s', lts.Tr s α s' → rank s' < rank s ∨ s' = s)
    {ss : ωSequence S} {αs : ωSequence L} (hexec : lts.OmegaExecution ss αs) :
    ∃ N, ∀ k ≥ N, ss k = ss N := by
  have hex : ∃ n, ∃ k, rank (ss k) = n := ⟨rank (ss 0), 0, rfl⟩
  classical
  let m₀ := Nat.find hex
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have hmin : ∀ k, m₀ ≤ rank (ss k) := fun k ↦ Nat.find_min' hex ⟨k, rfl⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero => rfl
  | succ r ih =>
    rcases hstep _ _ _ (hexec (N + r)) with hlt | heq
    · have hle : rank (ss (N + r)) = m₀ := by rw [ih, hN]
      have hge : m₀ ≤ rank (ss (N + r + 1)) := hmin (N + r + 1)
      omega
    · rw [Nat.add_succ, heq, ih]

private lemma not_gf_atom_of_forall_not_mem {PropVar Act S : Type*}
    (P : Process PropVar Act S) (p : PropVar) (ss : ωSequence S)
    (hnot : ∀ i, p ∉ P.label (ss i)) :
    ¬ (LTLFormula.always (.eventually (.atom p))).ModelsWord (P.labelTrace ss) := by
  intro hgf
  rw [LTLFormula.modelsWord_iff, LTLFormula.sat_always_eventually_iff] at hgf
  obtain ⟨k, _, hk⟩ := Filter.frequently_atTop.mp hgf 0
  rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply] at hk
  exact hnot k hk

/-- **Appendix Theorem (`main.tex:1229-1251`, Drop Gadget Livelock Freedom)**:
no infinite run of `D_ℓ(c)` confined to non-`End` states ever visits `done` (or satisfies
`G F done`). -/
theorem dropGadget_no_nonEnd_livelock {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (DropState ℓ)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (_hrun : (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs)
    (hnonEnd : ∀ i, ss i ≠ .endState) :
    ¬ (LTLFormula.always (.eventually (.atom done))).ModelsWord
        ((dropGadget (PropVar := PropVar) (M := M) cid ℓ done).labelTrace ss) :=
  not_gf_atom_of_forall_not_mem _ done ss fun i => by
    cases hs : ss i with
    | endState => exact absurd hs (hnonEnd i)
    | main _ => simp [dropGadget]

private lemma gf_done_iff_eventually_end {PropVar Act S : Type*}
    (P : Process PropVar Act S) (done : PropVar) (endS : S)
    (hlbl : ∀ s, done ∈ P.label s ↔ s = endS)
    (htrEnd : ∀ α s', P.Tr endS α s' → α = none ∧ s' = endS)
    {ss : ωSequence S} {αs : ωSequence (Option Act)} (hrun : P.Run ss αs) :
    (LTLFormula.always (.eventually (.atom done))).ModelsWord (P.labelTrace ss) ↔
      ∃ N, ∀ k ≥ N, ss k = endS ∧ αs k = none := by
  rw [LTLFormula.modelsWord_iff, LTLFormula.sat_always_eventually_iff]
  constructor
  · intro hgf
    obtain ⟨N, _, hN⟩ := Filter.frequently_atTop.mp hgf 0
    rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, hlbl] at hN
    have hstay : ∀ r, ss (N + r) = endS ∧ αs (N + r) = none := by
      intro r
      induction r with
      | zero =>
        have htr := hrun.tr N
        rw [hN] at htr
        exact ⟨hN, (htrEnd _ _ htr).1⟩
      | succ r ih =>
        have htr := hrun.tr (N + r)
        rw [ih.1] at htr
        have hs1 : ss (N + r + 1) = endS := (htrEnd _ _ htr).2
        have htr1 := hrun.tr (N + r + 1)
        rw [hs1] at htr1
        exact ⟨hs1, (htrEnd _ _ htr1).1⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hstay r
  · rintro ⟨N, hN⟩
    rw [Filter.frequently_atTop]
    intro n
    refine ⟨max n N, le_max_left n N, ?_⟩
    rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, hlbl]
    exact (hN (max n N) (le_max_right n N)).1

/-- Exact `G F done` characterization for `D_ℓ(c)`: an infinite run satisfies `G F done` iff it
eventually enters `End` and loops there via `End —τ→ End` forever (`main.tex:1250-1251`). -/
theorem dropGadget_gf_done_iff {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (DropState ℓ)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs) :
    (LTLFormula.always (.eventually (.atom done))).ModelsWord
      ((dropGadget (PropVar := PropVar) (M := M) cid ℓ done).labelTrace ss) ↔
      ∃ N, ∀ k ≥ N, ss k = .endState ∧ αs k = none :=
  gf_done_iff_eventually_end _ done .endState
    (fun s => by cases s <;> simp [dropGadget])
    (fun _ _ h => (dropTr_endState_iff (cid := cid)).mp h) hrun

/-- **Appendix Theorem (`main.tex:1229-1251`, Replay Gadget Livelock Freedom)**:
no infinite run of `R_ℓ(c)` confined to non-`End` states ever visits `done` (or satisfies
`G F done`). -/
theorem replayGadget_no_nonEnd_livelock {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReplayState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (_hrun : (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs)
    (hnonEnd : ∀ i, ss i ≠ .endState) :
    ¬ (LTLFormula.always (.eventually (.atom done))).ModelsWord
        ((replayGadget (PropVar := PropVar) (M := M) cid ℓ done).labelTrace ss) :=
  not_gf_atom_of_forall_not_mem _ done ss fun i => by
    cases hs : ss i with
    | endState => exact absurd hs (hnonEnd i)
    | consume _ _ | replay _ _ => simp [replayGadget]

/-- Exact `G F done` characterization for `R_ℓ(c)`: an infinite run satisfies `G F done` iff it
eventually enters `End` and loops there via `End —τ→ End` forever (`main.tex:1250-1251`). -/
theorem replayGadget_gf_done_iff {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReplayState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs) :
    (LTLFormula.always (.eventually (.atom done))).ModelsWord
      ((replayGadget (PropVar := PropVar) (M := M) cid ℓ done).labelTrace ss) ↔
      ∃ N, ∀ k ≥ N, ss k = .endState ∧ αs k = none :=
  gf_done_iff_eventually_end _ done .endState
    (fun s => by cases s <;> simp [replayGadget])
    (fun _ _ h => (replayTr_endState_iff (cid := cid)).mp h) hrun

/-- **Appendix Theorem (`main.tex:1229-1251`, Reorder Gadget Livelock Freedom)**:
no infinite run of `O_ℓ(c)` confined to non-`End` states ever visits `done` (or satisfies
`G F done`). -/
theorem reorderGadget_no_nonEnd_livelock {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReorderState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (_hrun : (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs)
    (hnonEnd : ∀ i, ss i ≠ .endState) :
    ¬ (LTLFormula.always (.eventually (.atom done))).ModelsWord
        ((reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).labelTrace ss) :=
  not_gf_atom_of_forall_not_mem _ done ss fun i => by
    cases hs : ss i with
    | endState => exact absurd hs (hnonEnd i)
    | init | consume _ _ | replay _ => simp [reorderGadget]

/-- Exact `G F done` characterization for `O_ℓ(c)`: an infinite run satisfies `G F done` iff it
eventually enters `End` and loops there via `End —τ→ End` forever (`main.tex:1250-1251`). -/
theorem reorderGadget_gf_done_iff {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReorderState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs) :
    (LTLFormula.always (.eventually (.atom done))).ModelsWord
      ((reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).labelTrace ss) ↔
      ∃ N, ∀ k ≥ N, ss k = .endState ∧ αs k = none :=
  gf_done_iff_eventually_end _ done .endState
    (fun s => by cases s <;> simp [reorderGadget])
    (fun _ _ h => (reorderTr_endState_iff (cid := cid)).mp h) hrun

/-- Every infinite run of `D_ℓ(c)` eventually stabilizes in a fixed state
(no non-trivial cyclic livelock between distinct states). -/
theorem dropGadget_eventually_const {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (DropState ℓ)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs) :
    ∃ N, ∀ k ≥ N, ss k = ss N :=
  eventually_const_of_rank dropRank (fun _ _ _ h ↦ dropTr_rank_lt_or_eq h) hrun.omegaExecution

/-- Every infinite run of `R_ℓ(c)` eventually stabilizes in a fixed state. -/
theorem replayGadget_eventually_const {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReplayState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs) :
    ∃ N, ∀ k ≥ N, ss k = ss N :=
  eventually_const_of_rank replayRank (fun _ _ _ h ↦ replayTr_rank_lt_or_eq h) hrun.omegaExecution

/-- Every infinite run of `O_ℓ(c)` eventually stabilizes in a fixed state. -/
theorem reorderGadget_eventually_const {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReorderState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).Run ss αs) :
    ∃ N, ∀ k ≥ N, ss k = ss N :=
  eventually_const_of_rank reorderRank (fun _ _ _ h ↦ reorderTr_rank_lt_or_eq h) hrun.omegaExecution

/-! ### Reorder Gadget Permutation Completeness and Message Delivery Soundness -/

/-- **All-permutations replay completeness (`main.tex:794-798`)**: from any buffered state
`ReorderState.replay b`, every permutation `ms` of `b.val` can be emitted via `send cid`
transitions ending in `ReorderState.replay BoundedBuf.empty` (and then `End`). -/
theorem reorderGadget_replay_perm_reachable {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    (b : BoundedBuf ℓ M) (ms : List M) (hperm : b.val.Perm ms) :
    (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).MTr
      (.replay b) (ms.map fun m ↦ some (.send cid m)) (.replay BoundedBuf.empty) := by
  induction ms generalizing b with
  | nil =>
    have hb : b = BoundedBuf.empty := by
      ext : 1
      rw [BoundedBuf.empty_val]
      exact hperm.symm.nil_eq.symm
    subst hb
    exact LTS.MTr.refl
  | cons m rest ih =>
    have hm : m ∈ b.val := hperm.symm.subset List.mem_cons_self
    obtain ⟨b'Val, her⟩ := IsEraseOne.exists_of_mem hm
    have hlen' : b'Val.length ≤ ℓ := (Nat.le_of_lt her.length_lt).trans b.length_le
    let b' : BoundedBuf ℓ M := ⟨b'Val, hlen'⟩
    have hperm' : b'.val.Perm rest := (her.perm.symm.trans hperm).cons_inv
    have hstep : (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).Tr
        (.replay b) (some (.send cid m)) (.replay b') := ⟨rfl, her⟩
    exact LTS.MTr.stepL hstep (ih b' hperm')

/-- **Message-delivery soundness (`main.tex:796-798`)**: every replay execution of `O_ℓ(c)` from
`ReorderState.replay b` to `ReorderState.replay BoundedBuf.empty` emits a list of `send cid`
actions whose messages form a permutation of `b.val`. -/
theorem reorderGadget_replay_sound {PropVar ChanId M : Type*} [Finite M]
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {b b' : BoundedBuf ℓ M} {μs : List (Option (ChannelAction ChanId M))}
    (hmtr : (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).MTr
      (.replay b) μs (.replay b')) :
    ∃ ms : List M, μs = ms.map (fun m ↦ some (.send cid m)) ∧ b.val.Perm (ms ++ b'.val) := by
  have hEndStay : ∀ {e s₃ : ReorderState ℓ M} {νs : List (Option (ChannelAction ChanId M))},
      (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).MTr e νs s₃ →
      e = .endState → s₃ = .endState := by
    intro e s₃ νs h
    induction h with
    | refl => intro he; exact he
    | @stepL a _ c _ _ h1 _ ih1 =>
      intro he
      subst he
      exact ih1 ((reorderTr_endState_iff (cid := cid)).mp h1).2
  generalize hs : ReorderState.replay b = s at hmtr
  generalize hs' : ReorderState.replay b' = s' at hmtr
  induction hmtr generalizing b with
  | refl =>
    cases hs'
    cases hs
    exact ⟨[], rfl, List.Perm.refl _⟩
  | @stepL s₁ μ s₂ μs' s₃ htr hrest ih =>
    subst hs
    cases μ with
    | none =>
      cases s₂ with
      | endState =>
        have hEnd := hEndStay hrest rfl
        rw [hEnd] at hs'
        cases hs'
      | init | consume _ _ | replay _ => exact False.elim htr
    | some a =>
      cases a with
      | send c m =>
        cases s₂ with
        | replay b₂ =>
          rcases htr with ⟨rfl, her⟩
          obtain ⟨ms, hμs', hperm⟩ := ih rfl hs'
          refine ⟨m :: ms, by simp [hμs'], ?_⟩
          exact her.perm.trans (hperm.cons m)
        | init | consume _ _ | endState => exact False.elim htr
      | recv _ _ | peek _ _ | skip _ => exact False.elim htr

end Papers.arxiv_2605_01721
