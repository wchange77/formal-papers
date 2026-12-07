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

public import Papers.arxiv_2605_01721.PSPACE
public import Papers.arxiv_2605_01721.TofuPSPACE
import Mathlib.Data.Fintype.Fin

/-!
# Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses jointly inhabiting all
major structures, decision problems, and theorem hypotheses of the formalization:

* A 4-state send–receive protocol `twoMsgProto` over a capacity-2 FIFO channel with 2-element
  message domain `Fin 2`, jointly inhabiting `ThreatModel` (`def:threat`) with clean-system
  correctness (`F received`) and non-triviality (`HasInfiniteRun`), together with a concrete
  Daisy attack (`ThreatModel.HasAttack`).
* A concrete drop-instrumented system `dropProto ∥ D_1(0)` exhibiting both a liveness violation
  (`decideModelCheck = false` for `F received`) and safety preservation
  (`decideModelCheck = true` for `G ¬dupReceived`) via `tofu_drop_sound_and_complete`
  (`prop:sound-complete`).
* Concrete non-trivial reorder permutation witness (`[0, 1] ↦ [1, 0]` in `O_2(0)`).
* A concrete 2-channel composability witness (`cids = ![0, 1]`, `D_1(0)` and `O_2(1)`) jointly
  inhabiting every hypothesis of `tofu_composability_sound_and_complete` (`prop:composability`).
* Concrete well-formed positive and negative instances of `RExistsASP` (`thm:easp-pspace`),
  `TofuBinaryModelCheckValid` (`main.tex:473`), and variable-arity multi-gadget
  `TofuModelCheckValid` (Remark `main.tex:496-502`).

## Main definitions

* `Papers.arxiv_2605_01721.WitnessProp`, `Papers.arxiv_2605_01721.TwoMsgState`,
  `Papers.arxiv_2605_01721.twoMsgProto`, `Papers.arxiv_2605_01721.twoMsgThreatModel`
* `Papers.arxiv_2605_01721.DropProtoState`, `Papers.arxiv_2605_01721.dropProto`,
  `Papers.arxiv_2605_01721.twoMsgWithDrop`
* `Papers.arxiv_2605_01721.exRExistsASPYes`, `Papers.arxiv_2605_01721.exRExistsASPNo`
* `Papers.arxiv_2605_01721.exTofuBinaryMCYes`, `Papers.arxiv_2605_01721.exTofuBinaryMCNo`
* `Papers.arxiv_2605_01721.exTofuMCYes`, `Papers.arxiv_2605_01721.exTofuMCNo`,
  `Papers.arxiv_2605_01721.exTofuMultiMCYes`, `Papers.arxiv_2605_01721.exTofuMultiMCNo`

## Main results

* `Papers.arxiv_2605_01721.twoMsgThreatModel_hasAttack`
* `Papers.arxiv_2605_01721.twoMsg_drop_breaks_liveness` and
  `Papers.arxiv_2605_01721.twoMsg_drop_preserves_safety`
* `Papers.arxiv_2605_01721.witness_reorder_swap_reachable`
* `Papers.arxiv_2605_01721.witness_composability_two_channels`
* `Papers.arxiv_2605_01721.exRExistsASPYes_mem`, `Papers.arxiv_2605_01721.exRExistsASPNo_notMem`,
  `Papers.arxiv_2605_01721.exRExistsASPNo_isThreatModel`
* `Papers.arxiv_2605_01721.exTofuBinaryMCYes_mem`, `Papers.arxiv_2605_01721.exTofuBinaryMCNo_notMem`
* `Papers.arxiv_2605_01721.exTofuMCYes_mem`, `Papers.arxiv_2605_01721.exTofuMCNo_notMem`,
  `Papers.arxiv_2605_01721.exTofuMultiMCYes_mem`, `Papers.arxiv_2605_01721.exTofuMultiMCNo_notMem`
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Set

/-! ### 1. Non-Degenerate Send–Receive Protocol and `ThreatModel` Witness -/

/-- Atomic propositions for the concrete 2-message send–receive witness protocols. -/
inductive WitnessProp where
  /-- Message has been transmitted onto channel `0`. -/
  | sent
  /-- Message has been delivered from channel `0`. -/
  | received
  /-- A duplicate message was delivered from channel `0`. -/
  | dupReceived
  /-- Done label for fault gadget on channel `0`. -/
  | done0
  /-- Done label for fault gadget on channel `1`. -/
  | done1
  deriving DecidableEq, Repr

/-- Four-state protocol tracking transmission, first receipt, and duplicate receipt. -/
inductive TwoMsgState where
  /-- Initial state prior to sending. -/
  | init
  /-- Message `0 : Fin 2` has been enqueued on channel `0`. -/
  | afterSend
  /-- Message `0 : Fin 2` has been received once. -/
  | afterRecv
  /-- A duplicate copy of message `0 : Fin 2` has been received. -/
  | afterDup
  deriving DecidableEq, Repr

instance instFintypeTwoMsgState : Fintype TwoMsgState where
  elems := {.init, .afterSend, .afterRecv, .afterDup}
  complete x := by cases x <;> simp

/-- Transition relation of `twoMsgProto`: sends `0 : Fin 2` on channel `0`, then awaits receipt
of `0 : Fin 2`, distinguishing single delivery (`afterRecv`) from duplicate delivery
(`afterDup`). -/
@[expose] def twoMsgTr :
    TwoMsgState → Option (ChannelAction (Fin 2) (Fin 2)) → TwoMsgState → Prop
  | .init, some (.send 0 0), .afterSend => True
  | .afterSend, some (.recv 0 0), .afterRecv => True
  | .afterRecv, some (.recv 0 0), .afterDup => True
  | .afterRecv, none, .afterRecv => True
  | .afterDup, none, .afterDup => True
  | _, _, _ => False

/-- Four-state send–receive protocol `P` over channel `0 : Fin 2` with message domain `Fin 2`.
`inputs` includes both `recvActions 0` and `peekActions 0` so `P` observes channel `0`'s full
output alphabet `Recv(0) ∪ Peek(0)` during clean composition. -/
def twoMsgProto : Process WitnessProp (ChannelAction (Fin 2) (Fin 2)) TwoMsgState where
  Tr := twoMsgTr
  ap := {.sent, .received, .dupReceived}
  ap_finite :=
    (Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))
  inputs := recvActions 0 ∪ peekActions 0
  inputs_finite := (finite_recvActions 0).union (finite_peekActions 0)
  outputs := sendActions 0
  outputs_finite := finite_sendActions 0
  disjoint_io := by
    rw [Set.disjoint_left]
    intro a ha hb
    obtain ⟨m', rfl⟩ := mem_sendActions_iff.mp hb
    rcases ha with hr | hp
    · obtain ⟨m, hm⟩ := mem_recvActions_iff.mp hr; cases hm
    · obtain ⟨m, hm⟩ := mem_peekActions_iff.mp hp; cases hm
  init := .init
  tr_valid s a s' htr := by
    cases s <;> cases a <;> cases s' <;> simp only [twoMsgTr] at htr
    · rename_i cid m
      fin_cases cid <;> fin_cases m <;> simp only at htr
      exact Or.inr (send_mem_sendActions 0 0)
    · rename_i cid m
      fin_cases cid <;> fin_cases m <;> simp only at htr
      exact Or.inl (Or.inl (recv_mem_recvActions 0 0))
    · rename_i cid m
      fin_cases cid <;> fin_cases m <;> simp only at htr
      exact Or.inl (Or.inl (recv_mem_recvActions 0 0))
  label
    | .init => ∅
    | .afterSend => {.sent}
    | .afterRecv => {.sent, .received}
    | .afterDup => {.sent, .received, .dupReceived}
  label_subset s p hp := by
    cases s with
    | init => exact False.elim hp
    | afterSend =>
      simp only [Set.mem_singleton_iff] at hp
      subst hp; exact Or.inl rfl
    | afterRecv =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | afterDup => exact hp

private theorem twoMsgProto_tr_iff (s s' : TwoMsgState)
    (α : Option (ChannelAction (Fin 2) (Fin 2))) :
    twoMsgProto.Tr s α s' ↔
      (s = .init ∧ α = some (.send 0 0) ∧ s' = .afterSend) ∨
      (s = .afterSend ∧ α = some (.recv 0 0) ∧ s' = .afterRecv) ∨
      (s = .afterRecv ∧ α = some (.recv 0 0) ∧ s' = .afterDup) ∨
      (s = .afterRecv ∧ α = none ∧ s' = .afterRecv) ∨
      (s = .afterDup ∧ α = none ∧ s' = .afterDup) := by
  cases s <;> cases α with
  | none => cases s' <;> simp [twoMsgProto, twoMsgTr]
  | some a =>
    cases a with
    | send c m => fin_cases c <;> fin_cases m <;> cases s' <;> simp [twoMsgProto, twoMsgTr]
    | recv c m => fin_cases c <;> fin_cases m <;> cases s' <;> simp [twoMsgProto, twoMsgTr]
    | peek _ _ => cases s' <;> simp [twoMsgProto, twoMsgTr]
    | skip _ => cases s' <;> simp [twoMsgProto, twoMsgTr]

/-- Liveness specification `F received`. -/
@[expose] def phiLive : LTLFormula WitnessProp := LTLFormula.eventually (.atom .received)

/-- Safety specification `G ¬dupReceived`. -/
@[expose] def phiSafe : LTLFormula WitnessProp := LTLFormula.always (.neg (.atom .dupReceived))

private def buf0 : BoundedBuf 2 (Fin 2) := ⟨[0], by decide⟩

private theorem twoMsg_disjoint_chan0 :
    Disjoint twoMsgProto.outputs
      (channelProcess (PropVar := WitnessProp) (⟨0, 2⟩ : Channel (Fin 2) (Fin 2))).outputs := by
  rw [Set.disjoint_left]
  intro a ha hb
  obtain ⟨m, rfl⟩ := mem_sendActions_iff.mp ha
  rw [channelProcess_outputs] at hb
  rcases hb with hr | hp
  · obtain ⟨m', hm⟩ := mem_recvActions_iff.mp hr; cases hm
  · obtain ⟨m', hm⟩ := mem_peekActions_iff.mp hp; cases hm

private theorem twoMsg_disjoint_chan0_ap :
    Disjoint twoMsgProto.ap
      (channelProcess (PropVar := WitnessProp) (⟨0, 2⟩ : Channel (Fin 2) (Fin 2))).ap := by
  simp

/-- Clean system `twoMsgProto ∥ channelProcess ⟨0, 2⟩`: clean executions strictly follow
`init → afterSend → afterRecv → afterRecv → …`. -/
def twoMsgClean : Process WitnessProp (ChannelAction (Fin 2) (Fin 2))
    (TwoMsgState × BoundedBuf 2 (Fin 2)) :=
  twoMsgProto.compose (channelProcess (⟨0, 2⟩ : Channel (Fin 2) (Fin 2)))
    twoMsg_disjoint_chan0 twoMsg_disjoint_chan0_ap

private theorem twoMsgClean_step0 :
    twoMsgClean.Tr (.init, BoundedBuf.empty) (some (.send 0 0)) (.afterSend, buf0) := by
  rw [twoMsgClean, Process.compose_tr_iff, Process.composeTr_iff]
  right; right
  refine ⟨.send 0 0, rfl, Or.inl ⟨send_mem_sendActions 0 0, ?_⟩, trivial, ?_⟩
  · rw [channelProcess_inputs]; exact send_mem_sendActions 0 0
  · rw [channelProcess_tr_iff]
    exact ⟨rfl, by simp [BoundedBuf.empty_val], by simp [BoundedBuf.empty_val, buf0]⟩

private theorem twoMsgClean_step1 :
    twoMsgClean.Tr (.afterSend, buf0) (some (.recv 0 0)) (.afterRecv, BoundedBuf.empty) := by
  rw [twoMsgClean, Process.compose_tr_iff, Process.composeTr_iff]
  right; right
  refine ⟨.recv 0 0, rfl, Or.inr ⟨?_, Or.inl (recv_mem_recvActions 0 0)⟩, trivial, ?_⟩
  · rw [channelProcess_outputs]; exact Or.inl (recv_mem_recvActions 0 0)
  · rw [channelProcess_tr_iff]
    exact ⟨rfl, by simp [buf0, BoundedBuf.empty_val]⟩

private theorem twoMsgClean_stutter :
    twoMsgClean.Tr (.afterRecv, BoundedBuf.empty) none (.afterRecv, BoundedBuf.empty) := by
  rw [twoMsgClean, Process.compose_tr_iff, Process.composeTr_iff]
  left
  exact ⟨trivial, rfl, fun _ h => by cases h⟩

private theorem twoMsgClean_from_init {α s'}
    (h : twoMsgClean.Tr (.init, BoundedBuf.empty) α s') :
    s' = (.afterSend, buf0) := by
  rw [twoMsgClean, Process.compose_tr_iff, Process.composeTr_iff] at h
  rcases h with ⟨hp, _, hnotC⟩ | ⟨hc, _, hnotP⟩ | ⟨a, rfl, _, hp, hc⟩
  · rw [twoMsgProto_tr_iff] at hp
    rcases hp with ⟨_, rfl, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
      try cases h0
    exact (hnotC (.send 0 0) rfl
      (Or.inl (by rw [channelProcess_inputs]; exact send_mem_sendActions 0 0))).elim
  · rw [channelProcess_tr_iff] at hc
    cases α with
    | none => cases hc
    | some a =>
      cases a with
      | send cid m =>
        rcases hc with ⟨rfl, _, _⟩
        exact (hnotP (.send 0 m) rfl (Or.inr (send_mem_sendActions 0 m))).elim
      | recv _ _ => rcases hc with ⟨_, hnil⟩; simp [BoundedBuf.empty_val] at hnil
      | peek _ _ => rcases hc with ⟨_, ⟨_, hnil⟩, _⟩; simp [BoundedBuf.empty_val] at hnil
      | skip _ => cases hc
  · rw [twoMsgProto_tr_iff] at hp
    rcases hp with ⟨_, ha, hs'⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
      try cases h0
    cases ha
    rw [channelProcess_tr_iff] at hc
    rcases hc with ⟨_, _, hbuf⟩
    simp only [BoundedBuf.empty_val, List.nil_append] at hbuf
    rcases s' with ⟨st, b⟩
    dsimp only at hs' hbuf
    subst hs'
    exact Prod.ext rfl (BoundedBuf.ext hbuf)

private theorem twoMsgClean_from_afterSend {α s'}
    (h : twoMsgClean.Tr (.afterSend, buf0) α s') :
    s' = (.afterRecv, BoundedBuf.empty) := by
  rw [twoMsgClean, Process.compose_tr_iff, Process.composeTr_iff] at h
  rcases h with ⟨hp, _, hnotC⟩ | ⟨hc, _, hnotP⟩ | ⟨a, rfl, _, hp, hc⟩
  · rw [twoMsgProto_tr_iff] at hp
    rcases hp with ⟨h0, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
      try cases h0
    exact (hnotC (.recv 0 0) rfl
      (Or.inr (by rw [channelProcess_outputs]; exact Or.inl (recv_mem_recvActions 0 0)))).elim
  · rw [channelProcess_tr_iff] at hc
    cases α with
    | none => cases hc
    | some a =>
      cases a with
      | send cid m =>
        rcases hc with ⟨rfl, _, _⟩
        exact (hnotP (.send 0 m) rfl (Or.inr (send_mem_sendActions 0 m))).elim
      | recv cid m =>
        rcases hc with ⟨rfl, _⟩
        exact (hnotP (.recv 0 m) rfl (Or.inl (Or.inl (recv_mem_recvActions 0 m)))).elim
      | peek cid m =>
        rcases hc with ⟨rfl, _, _⟩
        exact (hnotP (.peek 0 m) rfl (Or.inl (Or.inr (peek_mem_peekActions 0 m)))).elim
      | skip _ => cases hc
  · rw [twoMsgProto_tr_iff] at hp
    rcases hp with ⟨h0, _, _⟩ | ⟨_, ha, hs'⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
      try cases h0
    cases ha
    rw [channelProcess_tr_iff] at hc
    rcases hc with ⟨_, hcons⟩
    simp only [buf0] at hcons
    have hnil : s'.2.val = [] := (List.cons.inj hcons).2.symm
    rcases s' with ⟨st, b⟩
    dsimp only at hs' hnil
    subst hs'
    exact Prod.ext rfl (BoundedBuf.ext (hnil.trans BoundedBuf.empty_val.symm))

private theorem composeFin_one_eq {PropVar Act : Type*} {S_P S_Q : Type}
    (P : Process PropVar Act S_P) (Q : Process PropVar Act S_Q)
    (hPO : ∀ _ : Fin 1, Disjoint P.outputs Q.outputs)
    (hQQO : Pairwise fun _ _ : Fin 1 => Disjoint Q.outputs Q.outputs)
    (hPAP : ∀ _ : Fin 1, Disjoint P.ap Q.ap)
    (hQQAP : Pairwise fun _ _ : Fin 1 => Disjoint Q.ap Q.ap) :
    composeFin P (fun _ : Fin 1 => Q) hPO hQQO hPAP hQQAP =
      P.compose Q (hPO 0) (hPAP 0) := by
  have hzero := composeFin_zero P (fun _ : Fin 0 => Q)
    (fun i => hPO i.castSucc)
    (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
    (fun i => hPAP i.castSucc)
    (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))
  have hO0 : Disjoint
      (composeFin P (fun _ : Fin 0 => Q)
        (fun i => hPO i.castSucc)
        (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
        (fun i => hPAP i.castSucc)
        (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))).outputs
      Q.outputs := by
    rw [hzero]; exact hPO 0
  have hAP0 : Disjoint
      (composeFin P (fun _ : Fin 0 => Q)
        (fun i => hPO i.castSucc)
        (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
        (fun i => hPAP i.castSucc)
        (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))).ap
      Q.ap := by
    rw [hzero]; exact hPAP 0
  rw [composeFin_succ P (fun _ : Fin 1 => Q) hPO hQQO hPAP hQQAP hO0 hAP0]
  congr 1

/-- Concrete non-degenerate `ThreatModel` (`def:threat`): 4-state protocol `twoMsgProto`
composed with capacity-2 FIFO channel `⟨0, 2⟩` over `Fin 2`, clean liveness specification
`phiLive = F received`, and an infinite clean run. -/
def twoMsgThreatModel :
    ThreatModel WitnessProp (ChannelAction (Fin 2) (Fin 2)) TwoMsgState 0
      (fun _ => BoundedBuf 2 (Fin 2)) where
  proto := twoMsgProto
  env _ := channelProcess (⟨0, 2⟩ : Channel (Fin 2) (Fin 2))
  env_ap_empty _ := channelProcess_ap _
  disjoint_proto_env _ := twoMsg_disjoint_chan0
  pairwise_disjoint_env := fun i j hij => absurd (Fin.ext (by omega)) hij
  spec := phiLive
  clean_models := by
    have hsys := composeFin_one_eq twoMsgProto
      (channelProcess (PropVar := WitnessProp) (⟨0, 2⟩ : Channel (Fin 2) (Fin 2)))
      (fun _ => twoMsg_disjoint_chan0)
      (fun i j hij => absurd (Fin.ext (by omega)) hij)
      (fun _ => by rw [channelProcess_ap]; exact disjoint_bot_right)
      (fun _ _ _ => by dsimp only; rw [channelProcess_ap]; exact disjoint_bot_left)
    rw [hsys]
    change twoMsgClean.Models phiLive
    rw [Process.models_iff]
    intro ss αs hrun
    have h0 : ss 0 = (.init, BoundedBuf.empty) := by
      simpa [twoMsgClean, Process.compose_init, twoMsgProto, channelProcess_init] using hrun.init_eq
    have h1 : ss 1 = (.afterSend, buf0) :=
      twoMsgClean_from_init (by simpa [h0] using hrun.tr 0)
    have h2 : ss 2 = (.afterRecv, BoundedBuf.empty) :=
      twoMsgClean_from_afterSend (by simpa [h1] using hrun.tr 1)
    rw [LTLFormula.modelsWord_iff, phiLive, LTLFormula.sat_eventually_iff]
    refine ⟨2, Nat.zero_le 2, ?_⟩
    rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, h2, twoMsgClean, Process.compose_label]
    left
    simp [twoMsgProto]
  nontrivial := by
    have hsys := composeFin_one_eq twoMsgProto
      (channelProcess (PropVar := WitnessProp) (⟨0, 2⟩ : Channel (Fin 2) (Fin 2)))
      (fun _ => twoMsg_disjoint_chan0)
      (fun i j hij => absurd (Fin.ext (by omega)) hij)
      (fun _ => by rw [channelProcess_ap]; exact disjoint_bot_right)
      (fun _ _ _ => by dsimp only; rw [channelProcess_ap]; exact disjoint_bot_left)
    rw [hsys]
    change twoMsgClean.HasInfiniteRun
    rw [Process.hasInfiniteRun_iff]
    let ss : ωSequence (TwoMsgState × BoundedBuf 2 (Fin 2)) :=
      ⟨fun k => match k with
        | 0 => (.init, BoundedBuf.empty)
        | 1 => (.afterSend, buf0)
        | _ + 2 => (.afterRecv, BoundedBuf.empty)⟩
    let αs : ωSequence (Option (ChannelAction (Fin 2) (Fin 2))) :=
      ⟨fun k => match k with | 0 => some (.send 0 0) | 1 => some (.recv 0 0) | _ + 2 => none⟩
    refine ⟨ss, αs, Process.Run.mk ?_ fun k => ?_⟩
    · rw [twoMsgClean, Process.compose_init, channelProcess_init]; rfl
    · match k with
      | 0 => exact twoMsgClean_step0
      | 1 => exact twoMsgClean_step1
      | _ + 2 => exact twoMsgClean_stutter

/-- Non-vacuous attack witness on `twoMsgThreatModel`: the Daisy system `P ∥ Daisy(c)` admits an
infinite run violating `F received` (`def:threat`, `thm:easp-pspace`). -/
theorem twoMsgThreatModel_hasAttack : twoMsgThreatModel.HasAttack := by
  rw [ThreatModel.hasAttack_iff, ThreatModel.daisySystem_eq]
  let c0 := channelProcess (PropVar := WitnessProp) (⟨0, 2⟩ : Channel (Fin 2) (Fin 2))
  let D : Process WitnessProp (ChannelAction (Fin 2) (Fin 2)) PUnit.{1} :=
    { Tr := fun _ α _ => α = none ∨ ∃ a ∈ c0.inputs ∪ c0.outputs, α = some a
      ap := ∅
      ap_finite := Set.finite_empty
      inputs := c0.inputs
      inputs_finite := c0.inputs_finite
      outputs := c0.outputs
      outputs_finite := c0.outputs_finite
      disjoint_io := c0.disjoint_io
      init := PUnit.unit
      tr_valid := fun _ a _ h => by
        rcases h with h | ⟨a', ha', heq⟩
        · cases h
        · cases heq; exact ha'
      label := fun _ => ∅
      label_subset := fun _ => subset_rfl }
  have hsys :
      composeFin twoMsgThreatModel.proto
        (fun i : Fin 1 =>
          { Tr := fun _ α _ => α = none ∨
              ∃ a ∈ (twoMsgThreatModel.env i).inputs ∪ (twoMsgThreatModel.env i).outputs,
                α = some a
            ap := (∅ : Set WitnessProp)
            ap_finite := Set.finite_empty
            inputs := (twoMsgThreatModel.env i).inputs
            inputs_finite := (twoMsgThreatModel.env i).inputs_finite
            outputs := (twoMsgThreatModel.env i).outputs
            outputs_finite := (twoMsgThreatModel.env i).outputs_finite
            disjoint_io := (twoMsgThreatModel.env i).disjoint_io
            init := PUnit.unit
            tr_valid := fun _ a _ h => by
              rcases h with h | ⟨a', ha', heq⟩
              · cases h
              · cases heq; exact ha'
            label := fun _ => (∅ : Set WitnessProp)
            label_subset := fun _ => subset_rfl })
        twoMsgThreatModel.disjoint_proto_env
        twoMsgThreatModel.pairwise_disjoint_env
        (fun _ => disjoint_bot_right)
        (fun _ _ _ => disjoint_bot_left) =
      twoMsgProto.compose D twoMsg_disjoint_chan0 disjoint_bot_right :=
    composeFin_one_eq twoMsgProto D _ _ _ _
  rw [hsys]
  change ¬ (twoMsgProto.compose D twoMsg_disjoint_chan0 disjoint_bot_right).Models phiLive
  rw [Process.models_iff]
  push Not
  let ss : ωSequence (TwoMsgState × PUnit.{1}) :=
    ⟨fun k => match k with | 0 => (.init, PUnit.unit) | _ + 1 => (.afterSend, PUnit.unit)⟩
  let αs : ωSequence (Option (ChannelAction (Fin 2) (Fin 2))) :=
    ⟨fun k => match k with | 0 => some (.send 0 0) | _ + 1 => none⟩
  refine ⟨ss, αs, Process.Run.mk ?_ fun k => ?_, ?_⟩
  · rw [Process.compose_init]; rfl
  · rw [Process.compose_tr_iff, Process.composeTr_iff]
    match k with
    | 0 =>
      right; right
      have hmem : ChannelAction.send (0 : Fin 2) (0 : Fin 2) ∈ D.inputs := by
        change ChannelAction.send (0 : Fin 2) (0 : Fin 2) ∈ c0.inputs
        rw [channelProcess_inputs]; exact send_mem_sendActions 0 0
      exact ⟨.send 0 0, rfl, Or.inl ⟨send_mem_sendActions 0 0, hmem⟩,
        trivial, Or.inr ⟨.send 0 0, Or.inl hmem, rfl⟩⟩
    | _ + 1 =>
      right; left
      exact ⟨Or.inl rfl, rfl, fun _ h => by cases h⟩
  · rw [LTLFormula.modelsWord_iff, phiLive, LTLFormula.sat_eventually_iff]
    push Not
    intro k _
    rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, Process.compose_label]
    cases k with
    | zero => simp [ss, twoMsgProto, D]
    | succ k => simp [ss, twoMsgProto, D]

/-! ### 2. Drop Gadget Liveness Attack vs. Safety Preservation (`prop:sound-complete`) -/

/-- Four-state channel-exposing protocol state space for drop-gadget verification. -/
inductive DropProtoState where
  /-- Initial state before transmitting. -/
  | init
  /-- Message `0 : Fin 2` is in flight on channel `0`, deliverable or interceptable via
  `recv 0 0`. -/
  | inFlight
  /-- Message delivered cleanly to receiver (`received`). -/
  | delivered
  /-- Message intercepted and dropped by the fault gadget. -/
  | dropped
  deriving DecidableEq, Repr

instance instFintypeDropProtoState : Fintype DropProtoState where
  elems := {.init, .inFlight, .delivered, .dropped}
  complete x := by cases x <;> simp

/-- Transition relation of `dropProto`: moves `init → inFlight`, then either delivers locally via
`τ` (`delivered`) or synchronizes on `recv 0 0` with a drop gadget (`dropped`). -/
@[expose] def dropProtoTr :
    DropProtoState → Option (ChannelAction (Fin 2) (Fin 2)) → DropProtoState → Prop
  | .init, none, .inFlight => True
  | .inFlight, none, .delivered => True
  | .inFlight, some (.recv 0 0), .dropped => True
  | .delivered, none, .delivered => True
  | .dropped, none, .dropped => True
  | _, _, _ => False

/-- Four-state protocol exposing channel-0 receive actions (`O = Recv(0)`) for composition with
`D_1(0)`. -/
def dropProto : Process WitnessProp (ChannelAction (Fin 2) (Fin 2)) DropProtoState where
  Tr := dropProtoTr
  ap := {.sent, .received, .dupReceived}
  ap_finite :=
    (Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))
  inputs := ∅
  inputs_finite := Set.finite_empty
  outputs := recvActions 0
  outputs_finite := finite_recvActions 0
  disjoint_io := disjoint_bot_left
  init := .init
  tr_valid s a s' htr := by
    cases s <;> cases a <;> cases s' <;> simp only [dropProtoTr] at htr
    rename_i cid m
    fin_cases cid <;> fin_cases m <;> simp only at htr
    exact Or.inr (recv_mem_recvActions 0 0)
  label
    | .init => ∅
    | .inFlight => {.sent}
    | .delivered => {.sent, .received}
    | .dropped => {.sent}
  label_subset s p hp := by
    cases s with
    | init => exact False.elim hp
    | inFlight =>
      simp only [Set.mem_singleton_iff] at hp; subst hp; exact Or.inl rfl
    | delivered =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | dropped =>
      simp only [Set.mem_singleton_iff] at hp; subst hp; exact Or.inl rfl

private theorem dropProto_disjoint_drop_outputs :
    Disjoint dropProto.outputs
      (dropGadget (PropVar := WitnessProp) (M := Fin 2) (0 : Fin 2) 1 .done0).outputs := by
  simp

private theorem dropProto_disjoint_drop_ap :
    Disjoint dropProto.ap
      (dropGadget (PropVar := WitnessProp) (M := Fin 2) (0 : Fin 2) 1 .done0).ap := by
  rw [dropGadget_ap, Set.disjoint_left]
  intro p hp hdone
  simp only [dropProto, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hdone
  rcases hp with rfl | rfl | rfl <;> cases hdone

/-- Drop-instrumented system `dropProto ∥ D_1(0)`. -/
def twoMsgWithDrop :
    Process WitnessProp (ChannelAction (Fin 2) (Fin 2)) (DropProtoState × DropState 1) :=
  dropProto.compose (dropGadget (0 : Fin 2) 1 .done0)
    dropProto_disjoint_drop_outputs dropProto_disjoint_drop_ap

/-- Concrete drop-gadget attack (`prop:sound-complete`): `D_1(0)` intercepts `recv 0 0`,
stranding the protocol in `dropped` and making `decideModelCheck twoMsgWithDrop phiLive = false`. -/
theorem twoMsg_drop_breaks_liveness :
    decideModelCheck twoMsgWithDrop phiLive = false := by
  rw [Bool.eq_false_iff, twoMsgWithDrop]
  intro htrue
  have hmod := (tofu_drop_sound_and_complete dropProto (0 : Fin 2) 1 .done0
    dropProto_disjoint_drop_outputs dropProto_disjoint_drop_ap phiLive).mp htrue
  rw [Process.models_iff] at hmod
  let ss : ωSequence (DropProtoState × DropState 1) :=
    ⟨fun k => match k with
      | 0 => (.init, .main ⟨1, by omega⟩)
      | 1 => (.inFlight, .main ⟨1, by omega⟩)
      | 2 => (.dropped, .main ⟨0, by omega⟩)
      | _ + 3 => (.dropped, .endState)⟩
  let αs : ωSequence (Option (ChannelAction (Fin 2) (Fin 2))) :=
    ⟨fun k => match k with
      | 0 => none
      | 1 => some (.recv 0 0)
      | _ + 2 => none⟩
  have hrun : (dropProto.compose (dropGadget (0 : Fin 2) 1 .done0)
      dropProto_disjoint_drop_outputs dropProto_disjoint_drop_ap).Run ss αs := by
    refine Process.Run.mk ?_ fun k => ?_
    · rw [Process.compose_init, dropGadget_init]; rfl
    · rw [Process.compose_tr_iff, Process.composeTr_iff]
      match k with
      | 0 =>
        left
        exact ⟨trivial, rfl, fun _ h => by cases h⟩
      | 1 =>
        right; right
        refine ⟨.recv 0 0, rfl, Or.inl ⟨recv_mem_recvActions 0 0, ?_⟩, trivial, ?_⟩
        · rw [dropGadget_inputs]; exact Or.inl (recv_mem_recvActions 0 0)
        · rw [dropGadget_tr_iff]; exact ⟨rfl, by decide, rfl⟩
      | 2 =>
        right; left
        refine ⟨?_, rfl, fun _ h => by cases h⟩
        rw [dropGadget_tr_iff]; trivial
      | _ + 3 =>
        right; left
        refine ⟨?_, rfl, fun _ h => by cases h⟩
        rw [dropGadget_tr_iff]; trivial
  have hsat := hmod ss αs hrun
  rw [LTLFormula.modelsWord_iff, phiLive, LTLFormula.sat_eventually_iff] at hsat
  obtain ⟨k, _, hk⟩ := hsat
  rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, Process.compose_label] at hk
  rcases hk with hp | hdrop
  · match k with
    | 0 => simp [ss, dropProto] at hp
    | 1 => simp [ss, dropProto] at hp
    | 2 => simp [ss, dropProto] at hp
    | _ + 3 => simp [ss, dropProto] at hp
  · match k with
    | 0 =>
      change WitnessProp.received ∈ (dropGadget (0 : Fin 2) 1 .done0).label (.main _) at hdrop
      rw [dropGadget_label_main] at hdrop; exact hdrop
    | 1 =>
      change WitnessProp.received ∈ (dropGadget (0 : Fin 2) 1 .done0).label (.main _) at hdrop
      rw [dropGadget_label_main] at hdrop; exact hdrop
    | 2 =>
      change WitnessProp.received ∈ (dropGadget (0 : Fin 2) 1 .done0).label (.main _) at hdrop
      rw [dropGadget_label_main] at hdrop; exact hdrop
    | _ + 3 =>
      change WitnessProp.received ∈ (dropGadget (0 : Fin 2) 1 .done0).label .endState at hdrop
      rw [dropGadget_label_endState, Set.mem_singleton_iff] at hdrop
      cases hdrop

/-- Concrete safety preservation (`prop:sound-complete`): `D_1(0)` never causes duplicate delivery
in `twoMsgWithDrop`, so `decideModelCheck twoMsgWithDrop phiSafe = true`. -/
theorem twoMsg_drop_preserves_safety :
    decideModelCheck twoMsgWithDrop phiSafe = true := by
  rw [twoMsgWithDrop, tofu_drop_sound_and_complete dropProto (0 : Fin 2) 1 .done0
    dropProto_disjoint_drop_outputs dropProto_disjoint_drop_ap phiSafe]
  rw [Process.models_iff]
  intro ss αs _
  rw [LTLFormula.modelsWord_iff, phiSafe, LTLFormula.sat_always_iff]
  intro k _
  rw [LTLFormula.sat_neg_iff, LTLFormula.sat_atom_iff, Process.labelTrace_apply,
    Process.compose_label]
  rintro (hp | hdrop)
  · cases hs : (ss k).1 <;> rw [hs] at hp <;> simp [dropProto] at hp
  · cases hd : (ss k).2 with
    | main _ => rw [hd, dropGadget_label_main] at hdrop; exact hdrop
    | endState =>
      rw [hd, dropGadget_label_endState, Set.mem_singleton_iff] at hdrop
      cases hdrop

/-! ### 3. Reorder Permutation & Multi-Channel Composability Witnesses (`prop:composability`) -/

/-- Concrete reorder gadget witness (`main.tex:794-798`): `O_2(0)` over `Fin 2` can replay buffered
messages `[0, 1]` in reversed order `[1, 0]` to empty its replay buffer. -/
theorem witness_reorder_swap_reachable :
    (reorderGadget (PropVar := WitnessProp) (M := Fin 2) (0 : Fin 2) 2 .done0).MTr
      (.replay ⟨[(0 : Fin 2), 1], by decide⟩)
      [some (.send (0 : Fin 2) (1 : Fin 2)), some (.send (0 : Fin 2) (0 : Fin 2))]
      (.replay BoundedBuf.empty) := by
  have hperm : ([(0 : Fin 2), 1]).Perm [1, 0] := List.Perm.swap 1 0 []
  simpa using reorderGadget_replay_perm_reachable (PropVar := WitnessProp) (cid := (0 : Fin 2))
    (ℓ := 2) (done := .done0) ⟨[(0 : Fin 2), 1], by decide⟩ [(1 : Fin 2), 0] hperm

/-- Simple 2-channel receiver protocol with `O = ∅`, `I = Recv(0) ∪ Recv(1)`, `AP = {received}`. -/
def twoChanRxProto : Process WitnessProp (ChannelAction (Fin 2) (Fin 2)) Bool where
  Tr b α b' :=
    match b, α, b' with
    | false, some (.recv _ _), true => True
    | true, none, true => True
    | false, none, false => True
    | _, _, _ => False
  ap := {.received}
  ap_finite := Set.finite_singleton _
  inputs := recvActions 0 ∪ recvActions 1
  inputs_finite := (finite_recvActions 0).union (finite_recvActions 1)
  outputs := ∅
  outputs_finite := Set.finite_empty
  disjoint_io := disjoint_bot_right
  init := false
  tr_valid s a s' htr := by
    cases s <;> cases a <;> cases s' <;> simp only at htr
    rename_i cid m
    fin_cases cid
    · exact Or.inl (Or.inl (recv_mem_recvActions 0 m))
    · exact Or.inl (Or.inr (recv_mem_recvActions 1 m))
  label b := if b then {.received} else ∅
  label_subset b := by cases b <;> simp

private theorem twoChanRxProto_outputs : twoChanRxProto.outputs = ∅ := by
  rfl

/-- Concrete 2-channel composability witness (`prop:composability`): `twoChanRxProto` composed with
`D_1(0)` on channel `0` and `O_2(1)` on channel `1` jointly satisfies every hypothesis of
`tofu_composability_sound_and_complete`. -/
theorem witness_composability_two_channels (φ : LTLFormula WitnessProp) :
    let kinds : Fin 2 → GadgetKind := ![.drop, .reorder]
    let cids : Fin 2 → Fin 2 := ![0, 1]
    let limits : Fin 2 → ℕ := ![1, 2]
    let dones : Fin 2 → WitnessProp := ![.done0, .done1]
    let G := fun i : Fin 2 =>
      mkChannelGadget (PropVar := WitnessProp) (M := Fin 2) (kinds i) (cids i) (limits i) (dones i)
    let sys := composeFin twoChanRxProto G
      (fun _ => by rw [twoChanRxProto_outputs]; exact disjoint_bot_left)
      (fun i j hij => disjoint_outputs_mkChannelGadget (by
        fin_cases i <;> fin_cases j <;> simp_all [cids]))
      (fun i => by
        rw [mkChannelGadget_ap, Set.disjoint_left]
        intro p hp hdone
        simp only [twoChanRxProto, Set.mem_singleton_iff] at hp hdone
        subst hp; fin_cases i <;> simp [dones] at hdone)
      (fun i j hij => by
        dsimp only
        rw [mkChannelGadget_ap, mkChannelGadget_ap, Set.disjoint_singleton]
        fin_cases i <;> fin_cases j <;> simp_all [dones])
    decideModelCheck sys φ = true ↔ sys.Models φ := by
  have hcids : Function.Injective (![(0 : Fin 2), 1]) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have hdones : Function.Injective (![WitnessProp.done0, .done1]) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  exact tofu_composability_sound_and_complete twoChanRxProto
    ![.drop, .reorder] ![0, 1] ![1, 2] ![.done0, .done1]
    hcids hdones
    (fun _ => by rw [twoChanRxProto_outputs]; exact disjoint_bot_left)
    (fun i => by
      rw [mkChannelGadget_ap, Set.disjoint_left]
      intro p hp hdone
      simp only [twoChanRxProto, Set.mem_singleton_iff] at hp hdone
      subst hp; fin_cases i <;> simp at hdone)
    φ

/-! ### 4. Explicit `RExistsASP` and `TofuModelCheckValid` Positive/Negative Witnesses -/

/-- Explicit 3-state protocol `FinProcess` (states `0, 1, 2`, sends action `0`, receives action
`1`, labels `0` at every state and `1` only at state `2`). -/
@[expose] def exFinProto : FinProcess where
  init := 0
  inputs := [1]
  outputs := [0]
  labels := [[0], [0], [0, 1]]
  transitions := [(0, some 0, 1), (1, some 1, 2), (2, none, 2)]

/-- Explicit 2-state channel `FinProcess` (states `0, 1`, receives action `0`, outputs action `1`,
empty `AP`). -/
@[expose] def exFinChan : FinProcess where
  init := 0
  inputs := [0]
  outputs := [1]
  labels := [[], []]
  transitions := [(0, some 0, 1), (1, some 1, 0)]

/-- Second independent 1-state channel `FinProcess` (receives action `2`, outputs action `3`,
empty `AP`) for multi-gadget Tofu model-checking witnesses. -/
@[expose] def exFinChan2 : FinProcess where
  init := 0
  inputs := [2]
  outputs := [3]
  labels := [[]]
  transitions := [(0, some 2, 0), (0, some 3, 0)]

private theorem composeFin_singleton_eq' {PropVar Act : Type*} {S_P : Type}
    {S_Q : Fin 1 → Type} (P : Process PropVar Act S_P)
    (Q : ∀ i : Fin 1, Process PropVar Act (S_Q i))
    (hPO : ∀ i : Fin 1, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j : Fin 1 => Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i : Fin 1, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j : Fin 1 => Disjoint (Q i).ap (Q j).ap) :
    composeFin P Q hPO hQQO hPAP hQQAP = P.compose (Q 0) (hPO 0) (hPAP 0) := by
  have hzero := composeFin_zero P (fun i : Fin 0 => Q i.castSucc)
    (fun i => hPO i.castSucc)
    (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
    (fun i => hPAP i.castSucc)
    (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))
  have hO0 : Disjoint
      (composeFin P (fun i : Fin 0 => Q i.castSucc)
        (fun i => hPO i.castSucc)
        (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
        (fun i => hPAP i.castSucc)
        (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))).outputs
      (Q 0).outputs := by
    rw [hzero]; exact hPO 0
  have hAP0 : Disjoint
      (composeFin P (fun i : Fin 0 => Q i.castSucc)
        (fun i => hPO i.castSucc)
        (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
        (fun i => hPAP i.castSucc)
        (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))).ap
      (Q 0).ap := by
    rw [hzero]; exact hPAP 0
  rw [composeFin_succ P Q hPO hQQO hPAP hQQAP hO0 hAP0]
  congr 1

private theorem composeFin_singleton_models_iff' {PropVar Act S_P : Type}
    (P : Process PropVar Act S_P) (n : ℕ) (hn : n = 1)
    (S_Q : Fin n → Type) (Q : ∀ i : Fin n, Process PropVar Act (S_Q i))
    (hPO : ∀ i, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap)
    (φ : LTLFormula PropVar) :
    (composeFin P Q hPO hQQO hPAP hQQAP).Models φ ↔
      (P.compose (Q (Fin.cast hn.symm 0)) (hPO _) (hPAP _)).Models φ := by
  subst hn
  rw [composeFin_singleton_eq']
  rfl

private theorem composeFin_singleton_hasInfiniteRun_iff' {PropVar Act S_P : Type}
    (P : Process PropVar Act S_P) (n : ℕ) (hn : n = 1)
    (S_Q : Fin n → Type) (Q : ∀ i : Fin n, Process PropVar Act (S_Q i))
    (hPO : ∀ i, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap) :
    (composeFin P Q hPO hQQO hPAP hQQAP).HasInfiniteRun ↔
      (P.compose (Q (Fin.cast hn.symm 0)) (hPO _) (hPAP _)).HasInfiniteRun := by
  subst hn
  rw [composeFin_singleton_eq']
  rfl

private theorem exFinBin_run (hP : exFinProto.WellFormed) (hQ : exFinChan.WellFormed)
    (hPO : Disjoint (exFinProto.toProcess hP).outputs (exFinChan.toProcess hQ).outputs)
    (hPAP : Disjoint (exFinProto.toProcess hP).ap (exFinChan.toProcess hQ).ap) :
    ((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ) hPO hPAP).Run
      ⟨fun k => match k with
        | 0 => (⟨0, by decide⟩, ⟨0, by decide⟩)
        | 1 => (⟨1, by decide⟩, ⟨1, by decide⟩)
        | _ + 2 => (⟨2, by decide⟩, ⟨0, by decide⟩)⟩
      ⟨fun k => match k with | 0 => some 0 | 1 => some 1 | _ + 2 => none⟩ := by
  refine Process.Run.mk ?_ fun k => ?_
  · rw [Process.compose_init]
    refine Prod.ext ?_ ?_
    · change (⟨0, by decide⟩ : Fin exFinProto.labels.length) = (exFinProto.toProcess hP).init
      apply Fin.ext; rw [FinProcess.toProcess_init]; rfl
    · change (⟨0, by decide⟩ : Fin exFinChan.labels.length) = (exFinChan.toProcess hQ).init
      apply Fin.ext; rw [FinProcess.toProcess_init]; rfl
  · rw [Process.compose_tr_iff, Process.composeTr_iff]
    match k with
    | 0 =>
      right; right
      refine ⟨0, rfl, Or.inl ⟨by rw [FinProcess.toProcess_outputs]; decide,
        by rw [FinProcess.toProcess_inputs]; decide⟩,
        (FinProcess.toProcess_tr_iff _ _ _ _ _).mpr (by decide),
        (FinProcess.toProcess_tr_iff _ _ _ _ _).mpr (by decide)⟩
    | 1 =>
      right; right
      refine ⟨1, rfl, Or.inr ⟨by rw [FinProcess.toProcess_outputs]; decide,
        by rw [FinProcess.toProcess_inputs]; decide⟩,
        (FinProcess.toProcess_tr_iff _ _ _ _ _).mpr (by decide),
        (FinProcess.toProcess_tr_iff _ _ _ _ _).mpr (by decide)⟩
    | _ + 2 =>
      left
      refine ⟨(FinProcess.toProcess_tr_iff _ _ _ _ _).mpr ?_, rfl, fun _ h => by cases h⟩
      change (2, none, 2) ∈ exFinProto.transitions
      decide

private theorem exFinBin_models_eventually1 (hP : exFinProto.WellFormed)
    (hQ : exFinChan.WellFormed)
    (hPO : Disjoint (exFinProto.toProcess hP).outputs (exFinChan.toProcess hQ).outputs)
    (hPAP : Disjoint (exFinProto.toProcess hP).ap (exFinChan.toProcess hQ).ap) :
    ((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ) hPO hPAP).Models
      (LTLFormula.eventually (.atom 1)) := by
  rw [Process.models_iff]
  intro ss αs hrun
  have hs0 : ss 0 = (⟨0, by decide⟩, ⟨0, by decide⟩) := by
    rw [hrun.init_eq, Process.compose_init]
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> rw [FinProcess.toProcess_init] <;> rfl
  have hs1 : (ss 1).1.val = 1 ∧ (ss 1).2.val = 1 := by
    have htr0 := hrun.tr 0
    rw [hs0, Process.compose_tr_iff, Process.composeTr_iff] at htr0
    rcases htr0 with ⟨hp, _, hnot⟩ | ⟨hq, _, hnot⟩ | ⟨a, _, _, hp, hq⟩
    · rw [FinProcess.toProcess_tr_iff] at hp
      simp only [exFinProto, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨_, hα, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
      · have hm : (0 : ℕ) ∈ (exFinChan.toProcess hQ).inputs := by
          rw [FinProcess.toProcess_inputs]; decide
        exact absurd hm (hnot 0 hα ∘ Or.inl)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    · rw [FinProcess.toProcess_tr_iff] at hq
      simp only [exFinChan, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨_, hα, _⟩ | ⟨h1, _, _⟩
      · have hm : (0 : ℕ) ∈ (exFinProto.toProcess hP).outputs := by
          rw [FinProcess.toProcess_outputs]; decide
        exact absurd hm (hnot 0 hα ∘ Or.inr)
      · exact absurd h1 (by decide)
    · rw [FinProcess.toProcess_tr_iff] at hp hq
      simp only [exFinProto, List.mem_cons, Prod.mk.injEq, Option.some.injEq,
        List.not_mem_nil, or_false] at hp
      simp only [exFinChan, List.mem_cons, Prod.mk.injEq, Option.some.injEq,
        List.not_mem_nil, or_false] at hq
      rcases hp with ⟨_, rfl, hp1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · rcases hq with ⟨_, _, hq1⟩ | ⟨h1, _⟩
        · exact ⟨hp1, hq1⟩
        · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
  have hs2 : (ss 2).1.val = 2 := by
    have htr1 := hrun.tr 1
    have hs1' : ss 1 = (⟨1, by decide⟩, ⟨1, by decide⟩) :=
      Prod.ext (Fin.ext hs1.1) (Fin.ext hs1.2)
    rw [hs1', Process.compose_tr_iff, Process.composeTr_iff] at htr1
    rcases htr1 with ⟨hp, _, hnot⟩ | ⟨hq, _, hnot⟩ | ⟨a, _, _, hp, _⟩
    · rw [FinProcess.toProcess_tr_iff] at hp
      simp only [exFinProto, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨h0, _, _⟩ | ⟨_, hα, _⟩ | ⟨h2, _, _⟩
      · exact absurd h0 (by decide)
      · have hm : (1 : ℕ) ∈ (exFinChan.toProcess hQ).outputs := by
          rw [FinProcess.toProcess_outputs]; decide
        exact absurd hm (hnot 1 hα ∘ Or.inr)
      · exact absurd h2 (by decide)
    · rw [FinProcess.toProcess_tr_iff] at hq
      simp only [exFinChan, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨h0, _, _⟩ | ⟨_, hα, _⟩
      · exact absurd h0 (by decide)
      · have hm : (1 : ℕ) ∈ (exFinProto.toProcess hP).inputs := by
          rw [FinProcess.toProcess_inputs]; decide
        exact absurd hm (hnot 1 hα ∘ Or.inl)
    · rw [FinProcess.toProcess_tr_iff] at hp
      simp only [exFinProto, List.mem_cons, Prod.mk.injEq, Option.some.injEq,
        List.not_mem_nil, or_false] at hp
      rcases hp with ⟨h0, _⟩ | ⟨_, _, hp2⟩ | ⟨h2, _⟩
      · exact absurd h0 (by decide)
      · exact hp2
      · exact absurd h2 (by decide)
  rw [LTLFormula.modelsWord_iff]
  rw [LTLFormula.sat_eventually_iff]
  refine ⟨2, Nat.zero_le 2, ?_⟩
  rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, Process.compose_label]
  left
  rw [FinProcess.toProcess_label, Set.mem_ofPred_eq]
  have hs2f : (ss 2).1 = ⟨2, by decide⟩ := Fin.ext hs2
  rw [hs2f]
  decide

private theorem exFinBin_models_always0 (hP : exFinProto.WellFormed) (hQ : exFinChan.WellFormed)
    (hPO : Disjoint (exFinProto.toProcess hP).outputs (exFinChan.toProcess hQ).outputs)
    (hPAP : Disjoint (exFinProto.toProcess hP).ap (exFinChan.toProcess hQ).ap) :
    ((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ) hPO hPAP).Models
      (LTLFormula.always (.atom 0)) := by
  rw [Process.models_iff]
  intro ss αs _
  rw [LTLFormula.modelsWord_iff]
  rw [LTLFormula.sat_always_iff]
  intro k _
  rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, Process.compose_label]
  left
  rw [FinProcess.toProcess_label, Set.mem_ofPred_eq]
  rcases (ss k).1 with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [exFinProto]
  | 1, _ => simp [exFinProto]
  | 2, _ => simp [exFinProto]
  | _ + 3, hv => simp [exFinProto] at hv

/-- Concrete YES instance of `RExistsASP`: clean `exFinProto ∥ exFinChan ⊨ F (atom 1)` with an
infinite run, whereas `exFinProto ∥ Daisy(exFinChan) ⊭ F (atom 1)`. -/
@[expose] def exRExistsASPYes : RExistsASPInstance where
  proto := exFinProto
  envs := [exFinChan]
  formula := LTLFormula.eventually (.atom 1)

/-- Concrete NO instance of `RExistsASP`: clean `exFinProto ∥ exFinChan ⊨ G (atom 0)` with an
infinite run, and every state of `exFinProto` satisfies `atom 0`, so even
`exFinProto ∥ Daisy(exFinChan) ⊨ G (atom 0)`. -/
@[expose] def exRExistsASPNo : RExistsASPInstance where
  proto := exFinProto
  envs := [exFinChan]
  formula := LTLFormula.always (.atom 0)

/-- `exRExistsASPYes` satisfies all semantic obligations of `def:threat` (`IsThreatModel`) and
belongs to `RExistsASP`. -/
theorem exRExistsASPYes_mem : exRExistsASPYes ∈ RExistsASP := by
  have hWF : exRExistsASPYes.WellFormed :=
    (RExistsASPInstance.checkWellFormed_eq_true_iff exRExistsASPYes).mp (by decide)
  have hP : exFinProto.WellFormed := hWF.proto_wf
  have hQ : exFinChan.WellFormed := hWF.env_wf ⟨0, by decide⟩
  have hclean : (exRExistsASPYes.cleanSystem hWF).Models exRExistsASPYes.formula := by
    rw [RExistsASPInstance.cleanSystem_eq]
    rw [composeFin_singleton_models_iff' (exRExistsASPYes.proto.toProcess hWF.proto_wf)
      (exRExistsASPYes.envs.length - 1 + 1) rfl]
    change ((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ) _ _).Models
      (LTLFormula.eventually (.atom 1))
    exact exFinBin_models_eventually1 hP hQ _ _
  have hnontriv : (exRExistsASPYes.cleanSystem hWF).HasInfiniteRun := by
    rw [RExistsASPInstance.cleanSystem_eq]
    rw [composeFin_singleton_hasInfiniteRun_iff' (exRExistsASPYes.proto.toProcess hWF.proto_wf)
      (exRExistsASPYes.envs.length - 1 + 1) rfl]
    change ((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ) _ _).HasInfiniteRun
    rw [Process.hasInfiniteRun_iff]
    exact ⟨_, _, exFinBin_run hP hQ _ _⟩
  refine ⟨hWF, hclean, hnontriv, ?_⟩
  rw [← models_composeDaisies_iff_daisySystem exRExistsASPYes hWF, Process.models_iff]
  push Not
  let ss : ωSequence
      (Fin (composeDaisies exRExistsASPYes.proto exRExistsASPYes.envs).labels.length) :=
    ⟨fun k => match k with | 0 => ⟨0, by decide⟩ | _ + 1 => ⟨1, by decide⟩⟩
  let αs : ωSequence (Option ℕ) :=
    ⟨fun k => match k with | 0 => some 0 | _ + 1 => none⟩
  refine ⟨ss, αs, Process.Run.mk ?_ fun k => ?_, ?_⟩
  · apply Fin.ext; rw [FinProcess.toProcess_init]; rfl
  · rw [FinProcess.toProcess_tr_iff]
    cases k with
    | zero =>
      change (0, some 0, 1) ∈ (composeDaisies exFinProto [exFinChan]).transitions
      decide
    | succ _ =>
      change (1, none, 1) ∈ (composeDaisies exFinProto [exFinChan]).transitions
      decide
  · rw [LTLFormula.modelsWord_iff]
    change ¬ LTLFormula.Sat _ 0 (LTLFormula.eventually (.atom 1))
    rw [LTLFormula.sat_eventually_iff]
    push Not
    intro k _
    rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, FinProcess.toProcess_label]
    cases k with
    | zero =>
      change (1 : ℕ) ∉ ([0] : List ℕ)
      decide
    | succ _ =>
      change (1 : ℕ) ∉ ([0] : List ℕ)
      decide

/-- `exRExistsASPNo` satisfies the threat-model promise (`IsThreatModel`), showing its exclusion
from `RExistsASP` is due genuinely to absence of an attack rather than premise failure. -/
theorem exRExistsASPNo_isThreatModel : exRExistsASPNo.IsThreatModel := by
  have hWF : exRExistsASPNo.WellFormed :=
    (RExistsASPInstance.checkWellFormed_eq_true_iff exRExistsASPNo).mp (by decide)
  have hP : exFinProto.WellFormed := hWF.proto_wf
  have hQ : exFinChan.WellFormed := hWF.env_wf ⟨0, by decide⟩
  have hclean : (exRExistsASPNo.cleanSystem hWF).Models exRExistsASPNo.formula := by
    rw [RExistsASPInstance.cleanSystem_eq]
    rw [composeFin_singleton_models_iff' (exRExistsASPNo.proto.toProcess hWF.proto_wf)
      (exRExistsASPNo.envs.length - 1 + 1) rfl]
    change ((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ) _ _).Models
      (LTLFormula.always (.atom 0))
    exact exFinBin_models_always0 hP hQ _ _
  have hnontriv : (exRExistsASPNo.cleanSystem hWF).HasInfiniteRun := by
    rw [RExistsASPInstance.cleanSystem_eq]
    rw [composeFin_singleton_hasInfiniteRun_iff' (exRExistsASPNo.proto.toProcess hWF.proto_wf)
      (exRExistsASPNo.envs.length - 1 + 1) rfl]
    change ((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ) _ _).HasInfiniteRun
    rw [Process.hasInfiniteRun_iff]
    exact ⟨_, _, exFinBin_run hP hQ _ _⟩
  exact ⟨hWF, hclean, hnontriv⟩

/-- `exRExistsASPNo` satisfies `IsThreatModel` yet does NOT belong to `RExistsASP`. -/
theorem exRExistsASPNo_notMem : exRExistsASPNo ∉ RExistsASP := by
  rintro ⟨hWF, _, _, hnot⟩
  apply hnot
  rw [← models_composeDaisies_iff_daisySystem exRExistsASPNo hWF, Process.models_iff]
  intro ss αs _
  rw [LTLFormula.modelsWord_iff]
  change LTLFormula.Sat _ 0 (LTLFormula.always (.atom 0))
  rw [LTLFormula.sat_always_iff]
  intro k _
  rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, FinProcess.toProcess_label,
    Set.mem_ofPred_eq]
  rcases ss k with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [composeDaisies_labels, exRExistsASPNo, exFinProto]
  | 1, _ => simp [composeDaisies_labels, exRExistsASPNo, exFinProto]
  | 2, _ => simp [composeDaisies_labels, exRExistsASPNo, exFinProto]
  | _ + 3, hv => simp [composeDaisies_labels, exRExistsASPNo, exFinProto] at hv

/-- Concrete YES instance of `TofuBinaryModelCheckValid`: `(exFinProto, exFinChan, G (atom 0))`. -/
@[expose] def exTofuBinaryMCYes : TofuBinaryMCInstance where
  proto := exFinProto
  gadget := exFinChan
  formula := LTLFormula.always (.atom 0)

/-- Concrete NO instance of `TofuBinaryModelCheckValid`:
`(exFinProto, exFinChan, G (atom 1))` (fails at the initial state `0`). -/
@[expose] def exTofuBinaryMCNo : TofuBinaryMCInstance where
  proto := exFinProto
  gadget := exFinChan
  formula := LTLFormula.always (.atom 1)

/-- Concrete singleton YES instance of `TofuModelCheckValid`. -/
@[expose] def exTofuMCYes : TofuMCInstance where
  proto := exFinProto
  gadgets := [exFinChan]
  formula := LTLFormula.always (.atom 0)

/-- Concrete singleton NO instance of `TofuModelCheckValid`. -/
@[expose] def exTofuMCNo : TofuMCInstance where
  proto := exFinProto
  gadgets := [exFinChan]
  formula := LTLFormula.always (.atom 1)

/-- Concrete 2-gadget YES instance of `TofuModelCheckValid`:
`(exFinProto, [exFinChan, exFinChan2], G (atom 0))`. -/
@[expose] def exTofuMultiMCYes : TofuMCInstance where
  proto := exFinProto
  gadgets := [exFinChan, exFinChan2]
  formula := LTLFormula.always (.atom 0)

/-- Concrete 2-gadget NO instance of `TofuModelCheckValid`:
`(exFinProto, [exFinChan, exFinChan2], G (atom 1))`. -/
@[expose] def exTofuMultiMCNo : TofuMCInstance where
  proto := exFinProto
  gadgets := [exFinChan, exFinChan2]
  formula := LTLFormula.always (.atom 1)

/-- `exTofuBinaryMCYes` belongs to `TofuBinaryModelCheckValid`. -/
theorem exTofuBinaryMCYes_mem : exTofuBinaryMCYes ∈ TofuBinaryModelCheckValid := by
  have hWF : exTofuBinaryMCYes.WellFormed :=
    (TofuBinaryMCInstance.checkWellFormed_eq_true_iff exTofuBinaryMCYes).mp (by decide)
  rw [mem_tofuBinaryModelCheckValid_iff]
  exact ⟨hWF, exFinBin_models_always0 hWF.proto_wf hWF.gadget_wf _ _⟩

/-- `exTofuBinaryMCNo` does NOT belong to `TofuBinaryModelCheckValid`. -/
theorem exTofuBinaryMCNo_notMem : exTofuBinaryMCNo ∉ TofuBinaryModelCheckValid := by
  rw [mem_tofuBinaryModelCheckValid_iff]
  rintro ⟨hWF, hmod⟩
  have hP : exFinProto.WellFormed := hWF.proto_wf
  have hQ : exFinChan.WellFormed := hWF.gadget_wf
  have hPO : Disjoint (exFinProto.toProcess hP).outputs (exFinChan.toProcess hQ).outputs :=
    TofuBinaryMCInstance.disjoint_outputs hWF
  have hPAP : Disjoint (exFinProto.toProcess hP).ap (exFinChan.toProcess hQ).ap :=
    TofuBinaryMCInstance.disjoint_ap hWF
  change ((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ) hPO hPAP).Models
    (LTLFormula.always (.atom 1)) at hmod
  rw [Process.models_iff] at hmod
  have hsat := hmod _ _ (exFinBin_run hP hQ hPO hPAP)
  rw [LTLFormula.modelsWord_iff] at hsat
  change LTLFormula.Sat _ 0 (LTLFormula.always (.atom 1)) at hsat
  rw [LTLFormula.sat_always_iff] at hsat
  have h0 := hsat 0 (Nat.le_refl 0)
  rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, Process.compose_label] at h0
  rcases h0 with hp | hg
  · rw [FinProcess.toProcess_label] at hp
    change (1 : ℕ) ∈ ([0] : List ℕ) at hp
    exact absurd hp (by decide)
  · rw [FinProcess.toProcess_label] at hg
    change (1 : ℕ) ∈ ([] : List ℕ) at hg
    exact absurd hg (by decide)

/-- `exTofuMCYes` belongs to `TofuModelCheckValid`. -/
theorem exTofuMCYes_mem : exTofuMCYes ∈ TofuModelCheckValid :=
  (tofuModelCheck_singleton_iff_binary exTofuBinaryMCYes).mpr exTofuBinaryMCYes_mem

/-- `exTofuMCNo` does NOT belong to `TofuModelCheckValid`. -/
theorem exTofuMCNo_notMem : exTofuMCNo ∉ TofuModelCheckValid := by
  rw [show exTofuMCNo = ⟨exTofuBinaryMCNo.proto, [exTofuBinaryMCNo.gadget],
    exTofuBinaryMCNo.formula⟩ from rfl]
  rw [tofuModelCheck_singleton_iff_binary]
  exact exTofuBinaryMCNo_notMem

private theorem composeFin_two_eq {PropVar Act : Type*} {S_P : Type}
    {S_Q : Fin 2 → Type} (P : Process PropVar Act S_P)
    (Q : ∀ i : Fin 2, Process PropVar Act (S_Q i))
    (hPO : ∀ i : Fin 2, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j : Fin 2 => Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i : Fin 2, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j : Fin 2 => Disjoint (Q i).ap (Q j).ap) :
    composeFin P Q hPO hQQO hPAP hQQAP =
      (P.compose (Q 0) (hPO 0) (hPAP 0)).compose (Q 1)
        (by rw [Process.compose_outputs, Set.disjoint_union_left]
            exact ⟨hPO 1, hQQO (by decide)⟩)
        (by rw [Process.compose_ap, Set.disjoint_union_left]
            exact ⟨hPAP 1, hQQAP (by decide)⟩) := by
  have h1 := composeFin_singleton_eq' P (fun i : Fin 1 => Q i.castSucc)
    (fun i => hPO i.castSucc)
    (fun _ _ hij => hQQO ((Fin.castSucc_injective 1).ne hij))
    (fun i => hPAP i.castSucc)
    (fun _ _ hij => hQQAP ((Fin.castSucc_injective 1).ne hij))
  have hO1 : Disjoint
      (composeFin P (fun i : Fin 1 => Q i.castSucc)
        (fun i => hPO i.castSucc)
        (fun _ _ hij => hQQO ((Fin.castSucc_injective 1).ne hij))
        (fun i => hPAP i.castSucc)
        (fun _ _ hij => hQQAP ((Fin.castSucc_injective 1).ne hij))).outputs
      (Q (Fin.last 1)).outputs := by
    rw [h1, Process.compose_outputs, Set.disjoint_union_left]
    exact ⟨hPO 1, hQQO (by decide)⟩
  have hAP1 : Disjoint
      (composeFin P (fun i : Fin 1 => Q i.castSucc)
        (fun i => hPO i.castSucc)
        (fun _ _ hij => hQQO ((Fin.castSucc_injective 1).ne hij))
        (fun i => hPAP i.castSucc)
        (fun _ _ hij => hQQAP ((Fin.castSucc_injective 1).ne hij))).ap
      (Q (Fin.last 1)).ap := by
    rw [h1, Process.compose_ap, Set.disjoint_union_left]
    exact ⟨hPAP 1, hQQAP (by decide)⟩
  rw [composeFin_succ P Q hPO hQQO hPAP hQQAP hO1 hAP1]
  congr 1

private theorem composeFin_two_models_iff {PropVar Act S_P : Type}
    (P : Process PropVar Act S_P) (n : ℕ) (hn : n = 2)
    (S_Q : Fin n → Type) (Q : ∀ i : Fin n, Process PropVar Act (S_Q i))
    (hPO : ∀ i, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap)
    (φ : LTLFormula PropVar) :
    (composeFin P Q hPO hQQO hPAP hQQAP).Models φ ↔
      ((P.compose (Q (Fin.cast hn.symm 0)) (hPO _) (hPAP _)).compose
        (Q (Fin.cast hn.symm 1))
        (by rw [Process.compose_outputs, Set.disjoint_union_left]
            exact ⟨hPO _, hQQO (by
              intro h; exact absurd (congrArg Fin.val h) (by simp))⟩)
        (by rw [Process.compose_ap, Set.disjoint_union_left]
            exact ⟨hPAP _, hQQAP (by
              intro h; exact absurd (congrArg Fin.val h) (by simp))⟩)).Models
        φ := by
  subst hn
  rw [composeFin_two_eq]
  rfl

/-- `exTofuMultiMCYes` belongs to `TofuModelCheckValid`. -/
theorem exTofuMultiMCYes_mem : exTofuMultiMCYes ∈ TofuModelCheckValid := by
  have hWF : exTofuMultiMCYes.WellFormed :=
    (TofuMCInstance.checkWellFormed_eq_true_iff exTofuMultiMCYes).mp (by decide)
  have hWFc : exTofuMultiMCYes.toCompMC.WellFormed := hWF
  rw [mem_tofuModelCheckValid_iff]
  refine ⟨hWF, ?_⟩
  rw [TofuMCInstance.system_eq]
  change (exTofuMultiMCYes.toCompMC.system hWFc).Models exTofuMultiMCYes.formula
  rw [CompMCInstance.system_eq]
  rw [composeFin_two_models_iff (exTofuMultiMCYes.toCompMC.proto.toProcess hWFc.proto_wf)
    exTofuMultiMCYes.toCompMC.comps.length rfl]
  rw [Process.models_iff]
  intro ss αs _
  rw [LTLFormula.modelsWord_iff]
  change LTLFormula.Sat _ 0 (LTLFormula.always (.atom 0))
  rw [LTLFormula.sat_always_iff]
  intro k _
  rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, Process.compose_label]
  left
  rw [Process.compose_label]
  left
  rw [FinProcess.toProcess_label, Set.mem_ofPred_eq]
  rcases (ss k).1.1 with ⟨v, hv⟩
  match v, hv with
  | 0, _ => change (0 : ℕ) ∈ ([0] : List ℕ); decide
  | 1, _ => change (0 : ℕ) ∈ ([0] : List ℕ); decide
  | 2, _ => change (0 : ℕ) ∈ ([0, 1] : List ℕ); decide
  | _ + 3, hv =>
    change _ + 3 < 3 at hv
    omega

/-- `exTofuMultiMCNo` does NOT belong to `TofuModelCheckValid`. -/
theorem exTofuMultiMCNo_notMem : exTofuMultiMCNo ∉ TofuModelCheckValid := by
  rw [mem_tofuModelCheckValid_iff]
  rintro ⟨hWF, hmod⟩
  have hWFc : exTofuMultiMCNo.toCompMC.WellFormed := hWF
  rw [TofuMCInstance.system_eq] at hmod
  change (exTofuMultiMCNo.toCompMC.system hWFc).Models exTofuMultiMCNo.formula at hmod
  rw [CompMCInstance.system_eq] at hmod
  rw [composeFin_two_models_iff (exTofuMultiMCNo.toCompMC.proto.toProcess hWFc.proto_wf)
    exTofuMultiMCNo.toCompMC.comps.length rfl] at hmod
  have hP : exFinProto.WellFormed := hWFc.proto_wf
  have hQ0 : exFinChan.WellFormed := hWFc.comp_wf ⟨0, by decide⟩
  have hQ1 : exFinChan2.WellFormed := hWFc.comp_wf ⟨1, by decide⟩
  have hPO0 : Disjoint (exFinProto.toProcess hP).outputs (exFinChan.toProcess hQ0).outputs :=
    CompMCInstance.disjoint_proto_comp hWFc ⟨0, by decide⟩
  have hPAP0 : Disjoint (exFinProto.toProcess hP).ap (exFinChan.toProcess hQ0).ap :=
    CompMCInstance.disjoint_proto_comp_ap hWFc ⟨0, by decide⟩
  have hPO1 : Disjoint ((exFinProto.toProcess hP).compose
      (exFinChan.toProcess hQ0) hPO0 hPAP0).outputs (exFinChan2.toProcess hQ1).outputs := by
    rw [Process.compose_outputs, Set.disjoint_union_left]
    exact ⟨CompMCInstance.disjoint_proto_comp hWFc ⟨1, by decide⟩,
      @CompMCInstance.pairwise_disjoint_comp _ hWFc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)⟩
  have hPAP1 : Disjoint ((exFinProto.toProcess hP).compose
      (exFinChan.toProcess hQ0) hPO0 hPAP0).ap (exFinChan2.toProcess hQ1).ap := by
    rw [Process.compose_ap, Set.disjoint_union_left]
    exact ⟨CompMCInstance.disjoint_proto_comp_ap hWFc ⟨1, by decide⟩,
      @CompMCInstance.pairwise_disjoint_comp_ap _ hWFc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)⟩
  change (((exFinProto.toProcess hP).compose (exFinChan.toProcess hQ0) hPO0 hPAP0).compose
    (exFinChan2.toProcess hQ1) hPO1 hPAP1).Models (LTLFormula.always (.atom 1)) at hmod
  have hbin := exFinBin_run hP hQ0 hPO0 hPAP0
  let ssBin : ωSequence (Fin exFinProto.labels.length × Fin exFinChan.labels.length) :=
    ⟨fun k => match k with
      | 0 => (⟨0, by decide⟩, ⟨0, by decide⟩)
      | 1 => (⟨1, by decide⟩, ⟨1, by decide⟩)
      | _ + 2 => (⟨2, by decide⟩, ⟨0, by decide⟩)⟩
  let αsBin : ωSequence (Option ℕ) :=
    ⟨fun k => match k with | 0 => some 0 | 1 => some 1 | _ + 2 => none⟩
  let s1 : Fin exFinChan2.labels.length := ⟨0, by decide⟩
  let ss : ωSequence ((Fin exFinProto.labels.length × Fin exFinChan.labels.length) ×
      Fin exFinChan2.labels.length) := ⟨fun k => (ssBin k, s1)⟩
  have hrun : (((exFinProto.toProcess hP).compose
      (exFinChan.toProcess hQ0) hPO0 hPAP0).compose
      (exFinChan2.toProcess hQ1) hPO1 hPAP1).Run ss αsBin := by
    refine Process.Run.mk ?_ fun k => ?_
    · rw [Process.compose_init]
      refine Prod.ext hbin.init_eq ?_
      apply Fin.ext; rw [FinProcess.toProcess_init]; rfl
    · rw [Process.compose_tr_iff, Process.composeTr_iff]
      left
      refine ⟨hbin.tr k, rfl, fun a ha => ?_⟩
      rintro (haIn | haOut)
      · rw [FinProcess.toProcess_inputs] at haIn
        match k with
        | 0 => change (some 0 : Option ℕ) = some a at ha; cases ha
               change (0 : ℕ) ∈ ([2] : List ℕ) at haIn; exact absurd haIn (by decide)
        | 1 => change (some 1 : Option ℕ) = some a at ha; cases ha
               change (1 : ℕ) ∈ ([2] : List ℕ) at haIn; exact absurd haIn (by decide)
        | k + 2 => change (none : Option ℕ) = some a at ha; cases ha
      · rw [FinProcess.toProcess_outputs] at haOut
        match k with
        | 0 => change (some 0 : Option ℕ) = some a at ha; cases ha
               change (0 : ℕ) ∈ ([3] : List ℕ) at haOut; exact absurd haOut (by decide)
        | 1 => change (some 1 : Option ℕ) = some a at ha; cases ha
               change (1 : ℕ) ∈ ([3] : List ℕ) at haOut; exact absurd haOut (by decide)
        | k + 2 => change (none : Option ℕ) = some a at ha; cases ha
  rw [Process.models_iff] at hmod
  have hsat := hmod ss αsBin hrun
  rw [LTLFormula.modelsWord_iff] at hsat
  change LTLFormula.Sat _ 0 (LTLFormula.always (.atom 1)) at hsat
  rw [LTLFormula.sat_always_iff] at hsat
  have h0 := hsat 0 (Nat.le_refl 0)
  rw [LTLFormula.sat_atom_iff, Process.labelTrace_apply, Process.compose_label] at h0
  rcases h0 with hleft | hg1
  · rw [Process.compose_label] at hleft
    rcases hleft with hp | hg0
    · rw [FinProcess.toProcess_label] at hp
      change (1 : ℕ) ∈ ([0] : List ℕ) at hp
      exact absurd hp (by decide)
    · rw [FinProcess.toProcess_label] at hg0
      change (1 : ℕ) ∈ ([] : List ℕ) at hg0
      exact absurd hg0 (by decide)
  · rw [FinProcess.toProcess_label] at hg1
    change (1 : ℕ) ∈ ([] : List ℕ) at hg1
    exact absurd hg1 (by decide)

end Papers.arxiv_2605_01721
