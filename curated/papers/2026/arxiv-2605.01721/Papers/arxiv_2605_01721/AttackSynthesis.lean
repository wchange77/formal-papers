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

public import Papers.arxiv_2605_01721.Gadgets
import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Logic.Relation

/-!
# Threat Models, Daisy Gadgets, Soundness and Completeness, and Multi-Channel Composability

This module formalizes Section 2.4, Section 3.4, and Appendix Theorem `prop:composability` from
Ginesin, von Hippel, and Nita-Rotaru, *Automated Channel Fault Analysis with Tofu*
(`arXiv:2605.01721`):

* The Daisy gadget `Daisy(Q)` and behavioral inclusion `Gadget(Q) ⊆ Daisy(Q)` (`main.tex:449-502`),
* Iterated `n`-ary asynchronous parallel composition `P ∥ Q₀ ∥ ⋯ ∥ Qₘ` (`def:composition`),
* Threat models `(P, (Qᵢ)ᵢ₌₀ᵐ, φ)` and the R-∃ASP attack synthesis problem (`def:threat`),
* Exact reduction of R-∃ASP to Büchi automaton language inclusion (`thm:easp-pspace`, reduction),
* Finite-state Büchi emptiness via accepting lasso search and terminating exhaustive model
  checking, establishing soundness and completeness (`prop:sound-complete`),
* Multi-channel gadget composability without inter-gadget synchronization constraints, preserving
  finiteness, soundness, and completeness (`prop:composability`).

## Main definitions

* `Papers.arxiv_2605_01721.daisyProcess`, `Papers.arxiv_2605_01721.Process.daisy`
* `Papers.arxiv_2605_01721.composeFin`, `Papers.arxiv_2605_01721.ThreatModel`
* `Papers.arxiv_2605_01721.productBuchi`, `Papers.arxiv_2605_01721.buchiHasLasso`,
  `Papers.arxiv_2605_01721.decideModelCheck`
* `Papers.arxiv_2605_01721.GadgetKind`, `Papers.arxiv_2605_01721.mkChannelGadget`

## Main results

* `Papers.arxiv_2605_01721.exists_attacker_iff_daisy`: Daisy equivalence for R-∃ASP.
* `Papers.arxiv_2605_01721.dropGadget_subset_daisy`,
  `Papers.arxiv_2605_01721.replayGadget_subset_daisy`,
  `Papers.arxiv_2605_01721.reorderGadget_subset_daisy`: `Gadget(Q) ⊆ Daisy(Q)` (Remark).
* `Papers.arxiv_2605_01721.ThreatModel.hasAttack_iff_not_buchi_le`: reduction of R-∃ASP to
  Büchi automaton language inclusion (`thm:easp-pspace`).
* `Papers.arxiv_2605_01721.buchi_nonempty_iff_lasso` and
  `Papers.arxiv_2605_01721.decideModelCheck_eq_true_iff`: exact finite lasso decision procedure.
* `Papers.arxiv_2605_01721.tofu_drop_sound_and_complete`,
  `Papers.arxiv_2605_01721.tofu_replay_sound_and_complete`,
  `Papers.arxiv_2605_01721.tofu_reorder_sound_and_complete`: soundness and completeness
  (`prop:sound-complete`).
* `Papers.arxiv_2605_01721.tofu_composability_sound_and_complete`: multi-channel composability
  (`prop:composability`).
-/

public section

namespace Papers.arxiv_2605_01721

universe u

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter Set

/-! ### Daisy Gadget and Behavioral Inclusion (`main.tex:449-502`) -/

/-- The 1-state Daisy gadget `Daisy(I, O)` nondeterministically exercising every action in
`I ∪ O ∪ {τ}` with empty atomic propositions (`main.tex:451-453`). -/
def daisyProcess {PropVar Act : Type*} (I O : Set Act)
    (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O) :
    Process PropVar Act Unit where
  Tr _ α _ := α = none ∨ ∃ a ∈ I ∪ O, α = some a
  ap := ∅
  ap_finite := Set.finite_empty
  inputs := I
  inputs_finite := hI
  outputs := O
  outputs_finite := hO
  disjoint_io := hd
  init := ()
  tr_valid := by
    intro _ a _ htr
    rcases htr with h | ⟨a', ha', heq⟩
    · cases h
    · cases heq; exact ha'
  label _ := ∅
  label_subset _ := subset_rfl

@[simp]
theorem daisyProcess_ap {PropVar Act : Type*} (I O : Set Act)
    (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O) :
    (daisyProcess (PropVar := PropVar) I O hI hO hd).ap = ∅ := by
  rfl

@[simp]
theorem daisyProcess_inputs {PropVar Act : Type*} (I O : Set Act)
    (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O) :
    (daisyProcess (PropVar := PropVar) I O hI hO hd).inputs = I := by
  rfl

@[simp]
theorem daisyProcess_outputs {PropVar Act : Type*} (I O : Set Act)
    (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O) :
    (daisyProcess (PropVar := PropVar) I O hI hO hd).outputs = O := by
  rfl

@[simp]
theorem daisyProcess_label {PropVar Act : Type*} (I O : Set Act)
    (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O) (x : Unit) :
    (daisyProcess (PropVar := PropVar) I O hI hO hd).label x = ∅ := by
  rfl

theorem daisyProcess_tr_iff {PropVar Act : Type*} (I O : Set Act)
    (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O)
    {x y : Unit} {α : Option Act} :
    (daisyProcess (PropVar := PropVar) I O hI hO hd).Tr x α y ↔
      α = none ∨ ∃ a ∈ I ∪ O, α = some a :=
  Iff.rfl

/-- The Daisy gadget `Daisy(Q)` exercising the full I/O interface of process `Q`. -/
def Process.daisy {PropVar Act S : Type*} (Q : Process PropVar Act S) :
    Process PropVar Act Unit :=
  daisyProcess Q.inputs Q.outputs Q.inputs_finite Q.outputs_finite Q.disjoint_io

@[simp]
theorem Process.daisy_ap {PropVar Act S : Type*} (Q : Process PropVar Act S) :
    Q.daisy.ap = ∅ := by rfl

@[simp]
theorem Process.daisy_inputs {PropVar Act S : Type*} (Q : Process PropVar Act S) :
    Q.daisy.inputs = Q.inputs := by rfl

@[simp]
theorem Process.daisy_outputs {PropVar Act S : Type*} (Q : Process PropVar Act S) :
    Q.daisy.outputs = Q.outputs := by rfl

/-- Any process `A` whose I/O interface is contained in `(I, O)` has all its infinite action
traces included in those of `daisyProcess I O`. -/
theorem actionTrace_subset_daisy {PropVar Act S : Type*} (A : Process PropVar Act S)
    {I O : Set Act} (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O)
    (hIn : A.inputs ⊆ I) (hOut : A.outputs ⊆ O)
    {ss : ωSequence S} {αs : ωSequence (Option Act)} (hrun : A.Run ss αs) :
    (daisyProcess (PropVar := PropVar) I O hI hO hd).Run (ωSequence.const ()) αs := by
  refine Process.Run.mk rfl fun k ↦ ?_
  rw [daisyProcess_tr_iff]
  have htr := hrun.tr k
  cases ha : αs k with
  | none => exact Or.inl rfl
  | some a =>
    rw [ha] at htr
    exact Or.inr ⟨a, (Set.union_subset_union hIn hOut) (A.tr_valid _ _ _ htr), rfl⟩

/-- Simulation under parallel composition: if `A`'s interface is contained in `(I, O)` and `P`
shares no inputs or outputs with `(I, O)`, then every infinite run of `P ∥ A` maps to an infinite
run of `P ∥ Daisy(I, O)` with the identical `P`-state sequence. -/
theorem compose_run_sim_daisy {PropVar Act S_P S_A : Type*}
    (P : Process PropVar Act S_P) (A : Process PropVar Act S_A)
    {I O : Set Act} (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O)
    (hIn : A.inputs ⊆ I) (hOut : A.outputs ⊆ O)
    (hPI : Disjoint P.inputs I) (hPO : Disjoint P.outputs O)
    (hOA : Disjoint P.outputs A.outputs) (hAP : Disjoint P.ap A.ap)
    {ss : ωSequence (S_P × S_A)} {αs : ωSequence (Option Act)}
    (hrun : (P.compose A hOA hAP).Run ss αs) :
    (P.compose (daisyProcess I O hI hO hd)
        (by simpa only [daisyProcess_outputs] using hPO)
        (by rw [daisyProcess_ap]; exact disjoint_bot_right)).Run
      (ss.map fun p ↦ (p.1, ())) αs := by
  refine Process.Run.mk ?_ ?_
  · have h0 := hrun.init_eq
    rw [Process.compose_init] at h0
    simp [ωSequence.get_map, h0]
  · intro k
    have htr := (P.compose_tr_iff A hOA hAP).mp (hrun.tr k)
    rw [Process.compose_tr_iff, Process.composeTr_iff]
    rw [Process.composeTr_iff] at htr
    simp only [ωSequence.get_map, daisyProcess_inputs, daisyProcess_outputs]
    rcases htr with ⟨hp, _, _⟩ | ⟨ha, hs1, hnotP⟩ | ⟨a, hα, hsync, hp, _⟩
    · cases hα : αs k with
      | none =>
        rw [hα] at hp
        exact Or.inl ⟨hp, trivial, fun _ h ↦ by cases h⟩
      | some a =>
        rw [hα] at hp
        by_cases hmem : a ∈ I ∪ O
        · refine Or.inr (Or.inr ⟨a, rfl, ?_, hp,
            (daisyProcess_tr_iff I O hI hO hd).mpr (Or.inr ⟨a, hmem, rfl⟩)⟩)
          rcases P.tr_valid _ a _ hp with hPin | hPout
          · rcases hmem with hI' | hO'
            · exact (Set.disjoint_left.mp hPI hPin hI').elim
            · exact Or.inr ⟨hO', hPin⟩
          · rcases hmem with hI' | hO'
            · exact Or.inl ⟨hPout, hI'⟩
            · exact (Set.disjoint_left.mp hPO hPout hO').elim
        · exact Or.inl ⟨hp, trivial, fun a' ha' ↦ by cases ha'; exact hmem⟩
    · refine Or.inr (Or.inl ⟨?_, hs1, hnotP⟩)
      rw [daisyProcess_tr_iff]
      cases hα : αs k with
      | none => exact Or.inl rfl
      | some a =>
        rw [hα] at ha
        exact Or.inr ⟨a, (Set.union_subset_union hIn hOut) (A.tr_valid _ a _ ha), rfl⟩
    · refine Or.inr (Or.inr ⟨a, hα, ?_, hp, ?_⟩)
      · rcases hsync with ⟨hPout, hAin⟩ | ⟨hAout, hPin⟩
        · exact Or.inl ⟨hPout, hIn hAin⟩
        · exact Or.inr ⟨hOut hAout, hPin⟩
      · rw [daisyProcess_tr_iff]
        rcases hsync with ⟨_, hAin⟩ | ⟨hAout, _⟩
        · exact Or.inr ⟨a, Or.inl (hIn hAin), rfl⟩
        · exact Or.inr ⟨a, Or.inr (hOut hAout), rfl⟩

/-- If `P ∥ Daisy(I, O) ⊨ φ` for an LTL formula `φ` over `P.ap`, then `P ∥ A ⊨ φ` for every
compatible process `A` with `A.inputs ⊆ I` and `A.outputs ⊆ O`. -/
theorem models_compose_of_daisy {PropVar Act S_P S_A : Type*}
    (P : Process PropVar Act S_P) (A : Process PropVar Act S_A)
    {I O : Set Act} (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O)
    (hIn : A.inputs ⊆ I) (hOut : A.outputs ⊆ O)
    (hPI : Disjoint P.inputs I) (hPO : Disjoint P.outputs O)
    (hOA : Disjoint P.outputs A.outputs) (hAP : Disjoint P.ap A.ap)
    {φ : LTLFormula PropVar} (hφ : φ.atomicProps ⊆ P.ap)
    (hdaisy : (P.compose (daisyProcess I O hI hO hd)
      (by simpa only [daisyProcess_outputs] using hPO)
      (by rw [daisyProcess_ap]; exact disjoint_bot_right)).Models φ) :
    (P.compose A hOA hAP).Models φ := by
  rw [Process.models_iff]
  intro ss αs hrun
  have hsim := compose_run_sim_daisy P A hI hO hd hIn hOut hPI hPO hOA hAP hrun
  have hmod := (Process.models_iff _ _).mp hdaisy _ _ hsim
  rw [LTLFormula.modelsWord_iff] at hmod ⊢
  refine (LTLFormula.sat_congr_on_atomicProps (φ := φ) ?_ 0).mp hmod
  intro i p hp
  have hpP : p ∈ P.ap := hφ hp
  have hpNotA : p ∉ A.label (ss i).2 :=
    fun h ↦ Set.disjoint_left.mp hAP hpP (A.label_subset _ h)
  simp [Process.labelTrace_apply, Process.compose_label, hpNotA]

/-- **Daisy Equivalence Theorem (`main.tex:445-453`, von Hippel et al. 2020)**: under interface
compatibility, there exists a finite-state attacker `A` with interface contained in `(I, O)`
violating `φ` (over `P.ap`) if and only if `P ∥ Daisy(I, O) ⊭ φ`. -/
theorem exists_attacker_iff_daisy {PropVar Act S_P : Type*}
    (P : Process PropVar Act S_P)
    {I O : Set Act} (hI : I.Finite) (hO : O.Finite) (hd : Disjoint I O)
    (hPI : Disjoint P.inputs I) (hPO : Disjoint P.outputs O)
    {φ : LTLFormula PropVar} (hφ : φ.atomicProps ⊆ P.ap) :
    (∃ (S_A : Type) (_ : Finite S_A) (A : Process PropVar Act S_A)
        (hOA : Disjoint P.outputs A.outputs) (hAP : Disjoint P.ap A.ap),
        A.inputs ⊆ I ∧ A.outputs ⊆ O ∧ ¬ (P.compose A hOA hAP).Models φ) ↔
      ¬ (P.compose (daisyProcess I O hI hO hd)
          (by simpa only [daisyProcess_outputs] using hPO)
          (by rw [daisyProcess_ap]; exact disjoint_bot_right)).Models φ := by
  constructor
  · rintro ⟨S_A, _, A, hOA, hAP, hIn, hOut, hviol⟩ hdaisy
    exact hviol (models_compose_of_daisy P A hI hO hd hIn hOut hPI hPO hOA hAP hφ hdaisy)
  · intro hviol
    exact ⟨Unit, inferInstance, daisyProcess I O hI hO hd,
      by simpa only [daisyProcess_outputs] using hPO,
      by rw [daisyProcess_ap]; exact disjoint_bot_right,
      subset_rfl, subset_rfl, hviol⟩

/-- Erase gadget-internal `skip(c)` pass actions to silent `τ` (`none`) while preserving all
channel actions (`Send`, `Recv`, `Peek`). -/
@[expose] def hideChannelSkip {ChanId M : Type*} :
    Option (ChannelAction ChanId M) → Option (ChannelAction ChanId M)
  | some (.skip _) => none
  | α => α

private theorem hideChannelSkip_actionTrace_subset_channel_daisy
    {PropVar ChanId M S : Type*} [Finite M]
    (c : Channel ChanId M) (A : Process PropVar (ChannelAction ChanId M) S)
    (hAct : A.inputs ∪ A.outputs ⊆
      sendActions c.id ∪ recvActions c.id ∪ peekActions c.id ∪ {.skip c.id})
    {ss : ωSequence S} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : A.Run ss αs) :
    (channelProcess (PropVar := PropVar) c).daisy.Run (ωSequence.const ())
      (αs.map hideChannelSkip) := by
  refine Process.Run.mk rfl fun k ↦ ?_
  rw [Process.daisy, daisyProcess_tr_iff]
  have htr := hrun.tr k
  cases ha : αs k with
  | none =>
    simp [ωSequence.get_map, ha, hideChannelSkip]
  | some a =>
    rw [ha] at htr
    have hmem := hAct (A.tr_valid _ a _ htr)
    cases a with
    | skip cid =>
      simp [ωSequence.get_map, ha, hideChannelSkip]
    | send cid m =>
      simp only [ωSequence.get_map, ha, hideChannelSkip, channelProcess_inputs,
        channelProcess_outputs]
      rcases hmem with ((hS | hR) | hP) | hSk
      · exact Or.inr ⟨.send cid m, Or.inl hS, rfl⟩
      · obtain ⟨m', hm'⟩ := mem_recvActions_iff.mp hR; cases hm'
      · obtain ⟨m', hm'⟩ := mem_peekActions_iff.mp hP; cases hm'
      · cases hSk
    | recv cid m =>
      simp only [ωSequence.get_map, ha, hideChannelSkip, channelProcess_inputs,
        channelProcess_outputs]
      rcases hmem with ((hS | hR) | hP) | hSk
      · obtain ⟨m', hm'⟩ := mem_sendActions_iff.mp hS; cases hm'
      · exact Or.inr ⟨.recv cid m, Or.inr (Or.inl hR), rfl⟩
      · obtain ⟨m', hm'⟩ := mem_peekActions_iff.mp hP; cases hm'
      · cases hSk
    | peek cid m =>
      simp only [ωSequence.get_map, ha, hideChannelSkip, channelProcess_inputs,
        channelProcess_outputs]
      rcases hmem with ((hS | hR) | hP) | hSk
      · obtain ⟨m', hm'⟩ := mem_sendActions_iff.mp hS; cases hm'
      · obtain ⟨m', hm'⟩ := mem_recvActions_iff.mp hR; cases hm'
      · exact Or.inr ⟨.peek cid m, Or.inr (Or.inr hP), rfl⟩
      · cases hSk

/-- **Remark (`main.tex:496-502`)**: every action trace of the drop gadget `D_ℓ(c)`, after hiding
the gadget-internal `skip(c)` pass action to `τ`, is an action trace of
`Daisy(channelProcess c)`. -/
theorem dropGadget_subset_daisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (DropState ℓ)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (dropGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs) :
    (channelProcess (PropVar := PropVar) c).daisy.Run (ωSequence.const ())
      (αs.map hideChannelSkip) := by
  refine hideChannelSkip_actionTrace_subset_channel_daisy c _ ?_ hrun
  intro a ha
  simp only [dropGadget_inputs, dropGadget_outputs, Set.union_empty, Set.mem_union,
    Set.mem_singleton_iff] at ha
  rcases ha with hr | rfl
  · exact Or.inl (Or.inl (Or.inr hr))
  · exact Or.inr rfl

/-- **Remark (`main.tex:496-502`)**: every action trace of the replay gadget `R_ℓ(c)`, after
hiding the gadget-internal `skip(c)` pass action to `τ`, is an action trace of
`Daisy(channelProcess c)`. -/
theorem replayGadget_subset_daisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReplayState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (replayGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs) :
    (channelProcess (PropVar := PropVar) c).daisy.Run (ωSequence.const ())
      (αs.map hideChannelSkip) := by
  refine hideChannelSkip_actionTrace_subset_channel_daisy c _ ?_ hrun
  intro a ha
  simp only [replayGadget_inputs, replayGadget_outputs, Set.mem_union,
    Set.mem_singleton_iff] at ha
  rcases ha with (hp | rfl) | hs
  · exact Or.inl (Or.inr hp)
  · exact Or.inr rfl
  · exact Or.inl (Or.inl (Or.inl hs))

/-- **Remark (`main.tex:496-502`)**: every action trace of the reorder gadget `O_ℓ(c)`, after
hiding the gadget-internal `skip(c)` pass action to `τ`, is an action trace of
`Daisy(channelProcess c)`. -/
theorem reorderGadget_subset_daisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReorderState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (reorderGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs) :
    (channelProcess (PropVar := PropVar) c).daisy.Run (ωSequence.const ())
      (αs.map hideChannelSkip) := by
  refine hideChannelSkip_actionTrace_subset_channel_daisy c _ ?_ hrun
  intro a ha
  simp only [reorderGadget_inputs, reorderGadget_outputs, Set.mem_union,
    Set.mem_singleton_iff] at ha
  rcases ha with (hr | rfl) | hs
  · exact Or.inl (Or.inl (Or.inr hr))
  · exact Or.inr rfl
  · exact Or.inl (Or.inl (Or.inl hs))

/-- Channel-attacker Daisy process for channel `c`: exercises the gadget-side I/O interface
`(I = Recv(c) ∪ Peek(c) ∪ {skip(c)}, O = Send(c))` (`main.tex:496-502`, dual polarity to
`channelProcess c` augmented with `skip(c)`). -/
def channelAttackerDaisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) : Process PropVar (ChannelAction ChanId M) Unit :=
  daisyProcess (recvActions c.id ∪ peekActions c.id ∪ {.skip c.id}) (sendActions c.id)
    (((finite_recvActions c.id).union (finite_peekActions c.id)).union (Set.finite_singleton _))
    (finite_sendActions c.id)
    (by
      rw [Set.disjoint_left]
      intro _ ha hb
      obtain ⟨m', hm'⟩ := mem_sendActions_iff.mp hb
      rcases ha with (hr | hp) | rfl
      · obtain ⟨m, hm⟩ := mem_recvActions_iff.mp hr; rw [← hm] at hm'; cases hm'
      · obtain ⟨m, hm⟩ := mem_peekActions_iff.mp hp; rw [← hm] at hm'; cases hm'
      · cases hm')

@[simp]
theorem channelAttackerDaisy_inputs {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) :
    (channelAttackerDaisy (PropVar := PropVar) c).inputs =
      recvActions c.id ∪ peekActions c.id ∪ {.skip c.id} := by
  rfl

@[simp]
theorem channelAttackerDaisy_outputs {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) :
    (channelAttackerDaisy (PropVar := PropVar) c).outputs = sendActions c.id := by
  rfl

@[simp]
theorem channelAttackerDaisy_ap {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) :
    (channelAttackerDaisy (PropVar := PropVar) c).ap = ∅ := by
  rfl

/-- Direct (un-mapped) action-trace inclusion of `D_ℓ(c)` in `channelAttackerDaisy c`. -/
theorem dropGadget_subset_channelAttackerDaisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (DropState ℓ)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (dropGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs) :
    (channelAttackerDaisy (PropVar := PropVar) c).Run (ωSequence.const ()) αs := by
  refine actionTrace_subset_daisy _ _ _ _ (fun _ ha ↦ ?_) (by simp) hrun
  rw [dropGadget_inputs] at ha
  rcases ha with hr | rfl
  · exact Or.inl (Or.inl hr)
  · exact Or.inr rfl

/-- Direct (un-mapped) action-trace inclusion of `R_ℓ(c)` in `channelAttackerDaisy c`. -/
theorem replayGadget_subset_channelAttackerDaisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReplayState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (replayGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs) :
    (channelAttackerDaisy (PropVar := PropVar) c).Run (ωSequence.const ()) αs := by
  refine actionTrace_subset_daisy _ _ _ _ (fun _ ha ↦ ?_) (by simp) hrun
  rw [replayGadget_inputs] at ha
  rcases ha with hp | rfl
  · exact Or.inl (Or.inr hp)
  · exact Or.inr rfl

/-- Direct (un-mapped) action-trace inclusion of `O_ℓ(c)` in `channelAttackerDaisy c`. -/
theorem reorderGadget_subset_channelAttackerDaisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    {ss : ωSequence (ReorderState ℓ M)} {αs : ωSequence (Option (ChannelAction ChanId M))}
    (hrun : (reorderGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs) :
    (channelAttackerDaisy (PropVar := PropVar) c).Run (ωSequence.const ()) αs := by
  refine actionTrace_subset_daisy _ _ _ _ (fun _ ha ↦ ?_) (by simp) hrun
  rw [reorderGadget_inputs] at ha
  rcases ha with hr | rfl
  · exact Or.inl (Or.inl hr)
  · exact Or.inr rfl

/-- Composition soundness for `D_ℓ(c)` via `channelAttackerDaisy c`. -/
theorem models_compose_dropGadget_of_channelAttackerDaisy {PropVar ChanId M S_P : Type*}
    [Finite M] (P : Process PropVar (ChannelAction ChanId M) S_P)
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    (hPI : Disjoint P.inputs (recvActions c.id ∪ peekActions c.id ∪ {.skip c.id}))
    (hPO : Disjoint P.outputs (sendActions c.id))
    (hOA : Disjoint P.outputs (dropGadget (PropVar := PropVar) (M := M) c.id ℓ done).outputs)
    (hAP : Disjoint P.ap (dropGadget (PropVar := PropVar) (M := M) c.id ℓ done).ap)
    {φ : LTLFormula PropVar} (hφ : φ.atomicProps ⊆ P.ap)
    (hdaisy : (P.compose (channelAttackerDaisy c)
      (by simpa only [channelAttackerDaisy_outputs] using hPO)
      (by rw [channelAttackerDaisy_ap]; exact disjoint_bot_right)).Models φ) :
    (P.compose (dropGadget c.id ℓ done) hOA hAP).Models φ :=
  models_compose_of_daisy P (dropGadget c.id ℓ done) _ _ _
    (fun _ ha ↦ by
      rw [dropGadget_inputs] at ha
      rcases ha with hr | rfl
      · exact Or.inl (Or.inl hr)
      · exact Or.inr rfl)
    (by simp) hPI hPO hOA hAP hφ hdaisy

/-- Composition soundness for `R_ℓ(c)` via `channelAttackerDaisy c`. -/
theorem models_compose_replayGadget_of_channelAttackerDaisy {PropVar ChanId M S_P : Type*}
    [Finite M] (P : Process PropVar (ChannelAction ChanId M) S_P)
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    (hPI : Disjoint P.inputs (recvActions c.id ∪ peekActions c.id ∪ {.skip c.id}))
    (hPO : Disjoint P.outputs (sendActions c.id))
    (hOA : Disjoint P.outputs (replayGadget (PropVar := PropVar) (M := M) c.id ℓ done).outputs)
    (hAP : Disjoint P.ap (replayGadget (PropVar := PropVar) (M := M) c.id ℓ done).ap)
    {φ : LTLFormula PropVar} (hφ : φ.atomicProps ⊆ P.ap)
    (hdaisy : (P.compose (channelAttackerDaisy c)
      (by simpa only [channelAttackerDaisy_outputs] using hPO)
      (by rw [channelAttackerDaisy_ap]; exact disjoint_bot_right)).Models φ) :
    (P.compose (replayGadget c.id ℓ done) hOA hAP).Models φ :=
  models_compose_of_daisy P (replayGadget c.id ℓ done) _ _ _
    (fun _ ha ↦ by
      rw [replayGadget_inputs] at ha
      rcases ha with hp | rfl
      · exact Or.inl (Or.inr hp)
      · exact Or.inr rfl)
    (by simp) hPI hPO hOA hAP hφ hdaisy

/-- Composition soundness for `O_ℓ(c)` via `channelAttackerDaisy c`. -/
theorem models_compose_reorderGadget_of_channelAttackerDaisy {PropVar ChanId M S_P : Type*}
    [Finite M] (P : Process PropVar (ChannelAction ChanId M) S_P)
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar)
    (hPI : Disjoint P.inputs (recvActions c.id ∪ peekActions c.id ∪ {.skip c.id}))
    (hPO : Disjoint P.outputs (sendActions c.id))
    (hOA : Disjoint P.outputs (reorderGadget (PropVar := PropVar) (M := M) c.id ℓ done).outputs)
    (hAP : Disjoint P.ap (reorderGadget (PropVar := PropVar) (M := M) c.id ℓ done).ap)
    {φ : LTLFormula PropVar} (hφ : φ.atomicProps ⊆ P.ap)
    (hdaisy : (P.compose (channelAttackerDaisy c)
      (by simpa only [channelAttackerDaisy_outputs] using hPO)
      (by rw [channelAttackerDaisy_ap]; exact disjoint_bot_right)).Models φ) :
    (P.compose (reorderGadget c.id ℓ done) hOA hAP).Models φ :=
  models_compose_of_daisy P (reorderGadget c.id ℓ done) _ _ _
    (fun _ ha ↦ by
      rw [reorderGadget_inputs] at ha
      rcases ha with hr | rfl
      · exact Or.inl (Or.inl hr)
      · exact Or.inr rfl)
    (by simp) hPI hPO hOA hAP hφ hdaisy

/-- Counterexample showing why `skip(c)` erasure is required for trace inclusion in
`(channelProcess c).daisy`: the constant `skip(c)` run of `D_ℓ(c)` is not a run of
`(channelProcess c).daisy`. -/
theorem dropGadget_skip_not_in_channelProcess_daisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar) :
    ∃ ss αs, (dropGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs ∧
      ¬ (channelProcess (PropVar := PropVar) c).daisy.Run (ωSequence.const ()) αs := by
  refine ⟨ωSequence.const (.main ⟨ℓ, Nat.lt_succ_self ℓ⟩),
    ωSequence.const (some (.skip c.id)),
    Process.Run.mk (by simp) (fun _ ↦ by
      rw [dropGadget_tr_iff]; exact ⟨rfl, rfl⟩), fun hrun ↦ ?_⟩
  have htr := (daisyProcess_tr_iff _ _ _ _ _).mp (hrun.tr 0)
  rcases htr with hnone | ⟨a, ha, heq⟩
  · cases hnone
  · cases heq
    simp only [channelProcess_inputs, channelProcess_outputs, Set.mem_union] at ha
    rcases ha with hS | hR | hP
    · obtain ⟨_, hm⟩ := mem_sendActions_iff.mp hS; cases hm
    · obtain ⟨_, hm⟩ := mem_recvActions_iff.mp hR; cases hm
    · obtain ⟨_, hm⟩ := mem_peekActions_iff.mp hP; cases hm

/-- Counterexample showing why `skip(c)` erasure is required for `R_ℓ(c)` vs
`(channelProcess c).daisy`. -/
theorem replayGadget_skip_not_in_channelProcess_daisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar) :
    ∃ ss αs, (replayGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs ∧
      ¬ (channelProcess (PropVar := PropVar) c).daisy.Run (ωSequence.const ()) αs := by
  refine ⟨ωSequence.const (.consume ⟨ℓ, Nat.lt_succ_self ℓ⟩ BoundedBuf.empty),
    ωSequence.const (some (.skip c.id)),
    Process.Run.mk (by simp) (fun _ ↦ by
      rw [replayGadget_tr_iff]; exact ⟨rfl, rfl, rfl⟩), fun hrun ↦ ?_⟩
  have htr := (daisyProcess_tr_iff _ _ _ _ _).mp (hrun.tr 0)
  rcases htr with hnone | ⟨a, ha, heq⟩
  · cases hnone
  · cases heq
    simp only [channelProcess_inputs, channelProcess_outputs, Set.mem_union] at ha
    rcases ha with hS | hR | hP
    · obtain ⟨_, hm⟩ := mem_sendActions_iff.mp hS; cases hm
    · obtain ⟨_, hm⟩ := mem_recvActions_iff.mp hR; cases hm
    · obtain ⟨_, hm⟩ := mem_peekActions_iff.mp hP; cases hm

/-- Counterexample showing why `skip(c)` erasure is required for `O_ℓ(c)` vs
`(channelProcess c).daisy`. -/
theorem reorderGadget_skip_not_in_channelProcess_daisy {PropVar ChanId M : Type*} [Finite M]
    (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar) :
    ∃ ss αs, (reorderGadget (PropVar := PropVar) (M := M) c.id ℓ done).Run ss αs ∧
      ¬ (channelProcess (PropVar := PropVar) c).daisy.Run (ωSequence.const ()) αs := by
  refine ⟨ωSequence.const .init, ωSequence.const (some (.skip c.id)),
    Process.Run.mk (by simp) (fun _ ↦ by
      rw [reorderGadget_tr_iff]; rfl), fun hrun ↦ ?_⟩
  have htr := (daisyProcess_tr_iff _ _ _ _ _).mp (hrun.tr 0)
  rcases htr with hnone | ⟨a, ha, heq⟩
  · cases hnone
  · cases heq
    simp only [channelProcess_inputs, channelProcess_outputs, Set.mem_union] at ha
    rcases ha with hS | hR | hP
    · obtain ⟨_, hm⟩ := mem_sendActions_iff.mp hS; cases hm
    · obtain ⟨_, hm⟩ := mem_recvActions_iff.mp hR; cases hm
    · obtain ⟨_, hm⟩ := mem_peekActions_iff.mp hP; cases hm

/-- I/O polarity mismatch between `channelProcess c` and the gadgets of `sec:gadgets`:
`D_ℓ(c).inputs ⊈ (channelProcess c).inputs`, and for `Nonempty M`,
`R_ℓ(c).outputs ⊈ (channelProcess c).outputs` and `O_ℓ(c).outputs ⊈ (channelProcess c).outputs`. -/
theorem gadget_channelProcess_polarity_mismatch {PropVar ChanId M : Type*}
    [Finite M] [Nonempty M] (c : Channel ChanId M) (ℓ : ℕ) (done : PropVar) :
    ¬ ((dropGadget (PropVar := PropVar) (M := M) c.id ℓ done).inputs ⊆
        (channelProcess (PropVar := PropVar) c).inputs) ∧
      ¬ ((replayGadget (PropVar := PropVar) (M := M) c.id ℓ done).outputs ⊆
        (channelProcess (PropVar := PropVar) c).outputs) ∧
      ¬ ((reorderGadget (PropVar := PropVar) (M := M) c.id ℓ done).outputs ⊆
        (channelProcess (PropVar := PropVar) c).outputs) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem := h (by simp only [dropGadget_inputs]; exact Or.inr rfl)
    rw [channelProcess_inputs] at hmem
    obtain ⟨_, hm'⟩ := mem_sendActions_iff.mp hmem
    cases hm'
  · have hmem := h (by simp only [replayGadget_outputs]; exact send_mem_sendActions c.id m)
    rw [channelProcess_outputs] at hmem
    rcases hmem with hR | hP
    · obtain ⟨_, hm'⟩ := mem_recvActions_iff.mp hR; cases hm'
    · obtain ⟨_, hm'⟩ := mem_peekActions_iff.mp hP; cases hm'
  · have hmem := h (by simp only [reorderGadget_outputs]; exact send_mem_sendActions c.id m)
    rw [channelProcess_outputs] at hmem
    rcases hmem with hR | hP
    · obtain ⟨_, hm'⟩ := mem_recvActions_iff.mp hR; cases hm'
    · obtain ⟨_, hm'⟩ := mem_peekActions_iff.mp hP; cases hm'

/-! ### Iterated `n`-ary Composition and Threat Models (`def:composition`, `def:threat`) -/

/-- State space of the iterated asynchronous parallel composition `P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1}`. -/
@[expose] def ComposeState (S_P : Type u) : {n : ℕ} → (Fin n → Type u) → Type u
  | 0, _ => S_P
  | n + 1, S_Q => ComposeState S_P (fun i : Fin n ↦ S_Q i.castSucc) × S_Q (Fin.last n)

instance instFiniteComposeState {S_P : Type u} [Finite S_P] :
    ∀ {n : ℕ} {S_Q : Fin n → Type u} [∀ i, Finite (S_Q i)], Finite (ComposeState S_P S_Q)
  | 0, _, _ => by dsimp [ComposeState]; infer_instance
  | n + 1, S_Q, _ => by
    dsimp [ComposeState]
    have : Finite (ComposeState S_P (fun i : Fin n ↦ S_Q i.castSucc)) :=
      instFiniteComposeState
    infer_instance

instance instFintypeComposeState {S_P : Type u} [Fintype S_P] :
    ∀ {n : ℕ} {S_Q : Fin n → Type u} [∀ i, Fintype (S_Q i)], Fintype (ComposeState S_P S_Q)
  | 0, _, _ => by dsimp [ComposeState]; infer_instance
  | n + 1, S_Q, _ =>
    @instFintypeProd _ _ (@instFintypeComposeState S_P _ n (fun i ↦ S_Q i.castSucc)
      (fun i ↦ inferInstance)) inferInstance

instance instDecidableEqComposeState {S_P : Type u} [DecidableEq S_P] :
    ∀ {n : ℕ} {S_Q : Fin n → Type u} [∀ i, DecidableEq (S_Q i)], DecidableEq (ComposeState S_P S_Q)
  | 0, _, _ => by dsimp [ComposeState]; infer_instance
  | n + 1, S_Q, _ =>
    @instDecidableEqProd _ _ (@instDecidableEqComposeState S_P _ n (fun i ↦ S_Q i.castSucc)
      (fun i ↦ inferInstance)) inferInstance

/-- Bundled helper carrying the output and AP union invariants for iterated composition. -/
private structure ComposeAcc {PropVar Act : Type*} {S_P : Type u}
    (P : Process PropVar Act S_P) {n : ℕ} {S_Q : Fin n → Type u}
    (Q : ∀ i : Fin n, Process PropVar Act (S_Q i)) where
  proc : Process PropVar Act (ComposeState S_P S_Q)
  outputs_sub : proc.outputs ⊆ P.outputs ∪ ⋃ i : Fin n, (Q i).outputs
  ap_sub : proc.ap ⊆ P.ap ∪ ⋃ i : Fin n, (Q i).ap

private def composeFinAux {PropVar Act : Type*} {S_P : Type u} (P : Process PropVar Act S_P) :
    {n : ℕ} → {S_Q : Fin n → Type u} →
    (Q : ∀ i : Fin n, Process PropVar Act (S_Q i)) →
    (∀ i, Disjoint P.outputs (Q i).outputs) →
    (Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs) →
    (∀ i, Disjoint P.ap (Q i).ap) →
    (Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap) →
    ComposeAcc P Q
  | 0, _, _, _, _, _, _ =>
    { proc := P
      outputs_sub := Set.subset_union_left
      ap_sub := Set.subset_union_left }
  | n + 1, _, Q, hPO, hQQO, hPAP, hQQAP =>
    let prev := composeFinAux P (fun i : Fin n ↦ Q i.castSucc)
      (fun i ↦ hPO i.castSucc)
      (fun i j hij ↦ hQQO ((Fin.castSucc_injective n).ne hij))
      (fun i ↦ hPAP i.castSucc)
      (fun i j hij ↦ hQQAP ((Fin.castSucc_injective n).ne hij))
    have hO_last : Disjoint prev.proc.outputs (Q (Fin.last n)).outputs := by
      rw [Set.disjoint_left]
      intro a ha hlast
      rcases prev.outputs_sub ha with hP | hU
      · exact Set.disjoint_left.mp (hPO (Fin.last n)) hP hlast
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
        exact Set.disjoint_left.mp (hQQO (Fin.castSucc_ne_last i)) hi hlast
    have hAP_last : Disjoint prev.proc.ap (Q (Fin.last n)).ap := by
      rw [Set.disjoint_left]
      intro a ha hlast
      rcases prev.ap_sub ha with hP | hU
      · exact Set.disjoint_left.mp (hPAP (Fin.last n)) hP hlast
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
        exact Set.disjoint_left.mp (hQQAP (Fin.castSucc_ne_last i)) hi hlast
    { proc := prev.proc.compose (Q (Fin.last n)) hO_last hAP_last
      outputs_sub := by
        intro a ha
        rw [Process.compose_outputs] at ha
        rcases ha with hleft | hlast
        · rcases prev.outputs_sub hleft with hP | hU
          · exact Or.inl hP
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
            exact Or.inr (Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨Fin.last n, hlast⟩)
      ap_sub := by
        intro a ha
        rw [Process.compose_ap] at ha
        rcases ha with hleft | hlast
        · rcases prev.ap_sub hleft with hP | hU
          · exact Or.inl hP
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
            exact Or.inr (Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨Fin.last n, hlast⟩) }

/-- Iterated `n`-ary asynchronous parallel composition `P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1}`
(`def:composition`). -/
def composeFin {PropVar Act : Type*} {S_P : Type u} (P : Process PropVar Act S_P)
    {n : ℕ} {S_Q : Fin n → Type u}
    (Q : ∀ i : Fin n, Process PropVar Act (S_Q i))
    (hPO : ∀ i, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap) :
    Process PropVar Act (ComposeState S_P S_Q) :=
  (composeFinAux P Q hPO hQQO hPAP hQQAP).proc

/-- Base case of `composeFin`: composing `P` with zero environment processes yields `P`. -/
theorem composeFin_zero {PropVar Act : Type*} {S_P : Type u} (P : Process PropVar Act S_P)
    {S_Q : Fin 0 → Type u} (Q : ∀ i : Fin 0, Process PropVar Act (S_Q i))
    (hPO : ∀ i, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap) :
    composeFin P Q hPO hQQO hPAP hQQAP = P := by rfl

/-- Inductive step of `composeFin`: composing `P` with `n + 1` processes equals composing the
first `n`-fold composition with the last process `Q (Fin.last n)`. -/
theorem composeFin_succ {PropVar Act : Type*} {S_P : Type u} (P : Process PropVar Act S_P)
    {n : ℕ} {S_Q : Fin (n + 1) → Type u}
    (Q : ∀ i : Fin (n + 1), Process PropVar Act (S_Q i))
    (hPO : ∀ i, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap)
    (hO_last : Disjoint
      (composeFin P (fun i : Fin n ↦ Q i.castSucc)
        (fun i ↦ hPO i.castSucc)
        (fun _ _ hij ↦ hQQO ((Fin.castSucc_injective n).ne hij))
        (fun i ↦ hPAP i.castSucc)
        (fun _ _ hij ↦ hQQAP ((Fin.castSucc_injective n).ne hij))).outputs
      (Q (Fin.last n)).outputs)
    (hAP_last : Disjoint
      (composeFin P (fun i : Fin n ↦ Q i.castSucc)
        (fun i ↦ hPO i.castSucc)
        (fun _ _ hij ↦ hQQO ((Fin.castSucc_injective n).ne hij))
        (fun i ↦ hPAP i.castSucc)
        (fun _ _ hij ↦ hQQAP ((Fin.castSucc_injective n).ne hij))).ap
      (Q (Fin.last n)).ap) :
    composeFin P Q hPO hQQO hPAP hQQAP =
      (composeFin P (fun i : Fin n ↦ Q i.castSucc)
        (fun i ↦ hPO i.castSucc)
        (fun _ _ hij ↦ hQQO ((Fin.castSucc_injective n).ne hij))
        (fun i ↦ hPAP i.castSucc)
        (fun _ _ hij ↦ hQQAP ((Fin.castSucc_injective n).ne hij))).compose
        (Q (Fin.last n)) hO_last hAP_last := by rfl

/-- A threat model `(P, (Qᵢ)ᵢ₌₀ᵐ, φ)` (`def:threat`, `main.tex:432-443`). -/
structure ThreatModel (PropVar Act : Type*) (S_P : Type u) (m : ℕ)
    (S_Q : Fin (m + 1) → Type u) where
  /-- Protocol process `P`. -/
  proto : Process PropVar Act S_P
  /-- Environment / channel processes `Q₀, …, Qₘ`. -/
  env : ∀ i : Fin (m + 1), Process PropVar Act (S_Q i)
  /-- Each environment process `Qᵢ` has empty atomic propositions `AP = ∅`. -/
  env_ap_empty : ∀ i, (env i).ap = ∅
  /-- Disjointness of protocol and environment outputs for composition. -/
  disjoint_proto_env : ∀ i, Disjoint proto.outputs (env i).outputs
  /-- Pairwise disjointness of environment outputs for composition. -/
  pairwise_disjoint_env : Pairwise fun i j ↦ Disjoint (env i).outputs (env j).outputs
  /-- LTL correctness specification `φ`. -/
  spec : LTLFormula PropVar
  /-- The clean composite system `P ∥ Q₀ ∥ ⋯ ∥ Qₘ` satisfies `φ`. -/
  clean_models :
    (composeFin proto env disjoint_proto_env pairwise_disjoint_env
      (fun i ↦ by rw [env_ap_empty i]; exact disjoint_bot_right)
      (fun i _ _ ↦ by dsimp only; rw [env_ap_empty i]; exact disjoint_bot_left)).Models spec
  /-- Non-triviality: the clean composite system admits at least one infinite run. -/
  nontrivial :
    (composeFin proto env disjoint_proto_env pairwise_disjoint_env
      (fun i ↦ by rw [env_ap_empty i]; exact disjoint_bot_right)
      (fun i _ _ ↦ by dsimp only; rw [env_ap_empty i]; exact disjoint_bot_left)).HasInfiniteRun

namespace ThreatModel

variable {PropVar Act : Type*} {S_P : Type u} {m : ℕ} {S_Q : Fin (m + 1) → Type u}

/-- The clean composite system `P ∥ Q₀ ∥ ⋯ ∥ Qₘ` of a threat model. -/
def cleanSystem (T : ThreatModel PropVar Act S_P m S_Q) :
    Process PropVar Act (ComposeState S_P S_Q) :=
  composeFin T.proto T.env T.disjoint_proto_env T.pairwise_disjoint_env
    (fun i ↦ by rw [T.env_ap_empty i]; exact disjoint_bot_right)
    (fun i _ _ ↦ by dsimp only; rw [T.env_ap_empty i]; exact disjoint_bot_left)

/-- Unfolding equation for `ThreatModel.cleanSystem`. -/
theorem cleanSystem_eq (T : ThreatModel PropVar Act S_P m S_Q) :
    T.cleanSystem =
      composeFin T.proto T.env T.disjoint_proto_env T.pairwise_disjoint_env
        (fun i ↦ by rw [T.env_ap_empty i]; exact disjoint_bot_right)
        (fun i _ _ ↦ by dsimp only; rw [T.env_ap_empty i]; exact disjoint_bot_left) := by rfl

/-- The Daisy-instrumented composite system `P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ)` (`main.tex:449-450`). -/
def daisySystem (T : ThreatModel PropVar Act S_P m S_Q) :
    Process PropVar Act (ComposeState S_P (fun _ : Fin (m + 1) ↦ PUnit.{u + 1})) :=
  composeFin T.proto
    (fun i ↦
      { Tr := fun _ α _ ↦ α = none ∨ ∃ a ∈ (T.env i).inputs ∪ (T.env i).outputs, α = some a
        ap := (∅ : Set PropVar)
        ap_finite := Set.finite_empty
        inputs := (T.env i).inputs
        inputs_finite := (T.env i).inputs_finite
        outputs := (T.env i).outputs
        outputs_finite := (T.env i).outputs_finite
        disjoint_io := (T.env i).disjoint_io
        init := PUnit.unit
        tr_valid := fun _ a _ h ↦ by
          rcases h with h | ⟨a', ha', heq⟩
          · cases h
          · cases heq; exact ha'
        label := fun _ ↦ (∅ : Set PropVar)
        label_subset := fun _ ↦ subset_rfl })
    T.disjoint_proto_env
    T.pairwise_disjoint_env
    (fun _ ↦ disjoint_bot_right)
    (fun _ _ _ ↦ disjoint_bot_left)

/-- Unfolding equation for `ThreatModel.daisySystem`. -/
theorem daisySystem_eq (T : ThreatModel PropVar Act S_P m S_Q) :
    T.daisySystem =
      composeFin T.proto
        (fun i ↦
          { Tr := fun _ α _ ↦ α = none ∨ ∃ a ∈ (T.env i).inputs ∪ (T.env i).outputs, α = some a
            ap := (∅ : Set PropVar)
            ap_finite := Set.finite_empty
            inputs := (T.env i).inputs
            inputs_finite := (T.env i).inputs_finite
            outputs := (T.env i).outputs
            outputs_finite := (T.env i).outputs_finite
            disjoint_io := (T.env i).disjoint_io
            init := PUnit.unit
            tr_valid := fun _ a _ h ↦ by
              rcases h with h | ⟨a', ha', heq⟩
              · cases h
              · cases heq; exact ha'
            label := fun _ ↦ (∅ : Set PropVar)
            label_subset := fun _ ↦ subset_rfl })
        T.disjoint_proto_env
        T.pairwise_disjoint_env
        (fun _ ↦ disjoint_bot_right)
        (fun _ _ _ ↦ disjoint_bot_left) := by rfl

/-- The R-∃ASP attack synthesis predicate: `P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ) ⊭ φ`
(`main.tex:445-451`). -/
def HasAttack (T : ThreatModel PropVar Act S_P m S_Q) : Prop :=
  ¬ T.daisySystem.Models T.spec

/-- Characterization of `ThreatModel.HasAttack` as failure of `T.daisySystem.Models T.spec`. -/
theorem hasAttack_iff (T : ThreatModel PropVar Act S_P m S_Q) :
    T.HasAttack ↔ ¬ T.daisySystem.Models T.spec := by rfl

/-- **Theorem (`thm:easp-pspace`, Reduction to Büchi Automata Language Inclusion)**:
checking `P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ) ⊨ φ` reduces exactly to Büchi automaton language
inclusion `L(BA_{sys}) ⊆ L(BA_φ)`. -/
theorem not_hasAttack_iff_buchi_le (T : ThreatModel PropVar Act S_P m S_Q) :
    ¬ T.HasAttack ↔
      ωAcceptor.language T.daisySystem.toLabelBuchi ≤ ωAcceptor.language (ltlToBuchi T.spec) := by
  dsimp only [HasAttack]
  rw [not_not, T.daisySystem.models_iff_language_le]

/-- **Theorem (`thm:easp-pspace`, Attack Characterization)**: R-∃ASP holds iff Büchi automaton
language inclusion fails, equivalently iff `L(BA_{sys}) ∩ L(BA_{¬φ}) ≠ ∅`. -/
theorem hasAttack_iff_not_buchi_le (T : ThreatModel PropVar Act S_P m S_Q) :
    T.HasAttack ↔
      ¬ (ωAcceptor.language T.daisySystem.toLabelBuchi ≤
        ωAcceptor.language (ltlToBuchi T.spec)) := by
  dsimp only [HasAttack]
  rw [T.daisySystem.models_iff_language_le]

theorem hasAttack_iff_inter_nonempty (T : ThreatModel PropVar Act S_P m S_Q) :
    T.HasAttack ↔
      (ωAcceptor.language T.daisySystem.toLabelBuchi ⊓
        ωAcceptor.language (ltlToBuchi T.spec.neg)).toSet.Nonempty := by
  dsimp only [HasAttack]
  rw [T.daisySystem.not_models_iff_inter_nonempty]

end ThreatModel

/-! ### Finite Büchi Lasso Characterization and Exhaustive Model Checking (`prop:sound-complete`) -/

section LassoSearch

/-- Extract a finite multistep execution from `Relation.ReflTransGen B.UnlabelledTr`. -/
private lemma mTr_of_reflTransGen {S Sym : Type*} {B : BuchiAutomaton S Sym} {u v : S}
    (h : Relation.ReflTransGen B.UnlabelledTr u v) :
    ∃ w : List Sym, B.MTr u w v := by
  induction h with
  | refl => exact ⟨[], LTS.MTr.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨a, ha⟩ := hbc
    exact ⟨w ++ [a], LTS.MTr.stepR B.toLTS hw ha⟩

/-- Extract a nonempty finite multistep execution from `Relation.TransGen B.UnlabelledTr`. -/
private lemma nonempty_mTr_of_transGen {S Sym : Type*} {B : BuchiAutomaton S Sym} {u v : S}
    (h : Relation.TransGen B.UnlabelledTr u v) :
    ∃ w : List Sym, 0 < w.length ∧ B.MTr u w v := by
  induction h with
  | single huv =>
    obtain ⟨a, ha⟩ := huv
    exact ⟨[a], by simp, LTS.MTr.single B.toLTS ha⟩
  | @tail b c _ hbc ih =>
    obtain ⟨w, hpos, hw⟩ := ih
    obtain ⟨a, ha⟩ := hbc
    exact ⟨w ++ [a], by simp, LTS.MTr.stepR B.toLTS hw ha⟩

/-- **Finite Büchi Emptiness = Accepting Lasso**: a finite-state Büchi automaton has a nonempty
language if and only if some accepting state `a` is reachable from some start state `s₀` and
reachable from itself in at least one step. -/
theorem buchi_nonempty_iff_lasso {S Sym : Type*} [Finite S] (B : BuchiAutomaton S Sym) :
    (ωAcceptor.language B).toSet.Nonempty ↔
      ∃ s₀ ∈ B.start, ∃ a ∈ B.accept,
        Relation.ReflTransGen B.UnlabelledTr s₀ a ∧ Relation.TransGen B.UnlabelledTr a a := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨ss, ⟨h0, hexec⟩, hacc⟩ := hw
    obtain ⟨a, ha_acc, ha_freq⟩ := ωSequence.frequently_in_finite_type.mp hacc
    obtain ⟨k₁, _, hk₁⟩ := Filter.frequently_atTop.mp ha_freq 0
    obtain ⟨k₂, hk₂ge, hk₂⟩ := Filter.frequently_atTop.mp ha_freq (k₁ + 1)
    have hreach : ∀ m n, m ≤ n → Relation.ReflTransGen B.UnlabelledTr (ss m) (ss n) := by
      intro m n hmn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      induction r with
      | zero => exact .refl
      | succ r ih => exact ih.tail ⟨w (m + r), hexec (m + r)⟩
    have hprefix : Relation.ReflTransGen B.UnlabelledTr (ss 0) a := by
      rw [← hk₁]
      exact hreach 0 k₁ (Nat.zero_le k₁)
    have hcycle : Relation.TransGen B.UnlabelledTr a a := by
      have h1 : B.UnlabelledTr (ss k₁) (ss (k₁ + 1)) := ⟨w k₁, hexec k₁⟩
      have h2 : Relation.ReflTransGen B.UnlabelledTr (ss (k₁ + 1)) (ss k₂) :=
        hreach (k₁ + 1) k₂ hk₂ge
      rw [hk₁] at h1
      rw [hk₂] at h2
      exact Relation.TransGen.head' h1 h2
    exact ⟨ss 0, h0, a, ha_acc, hprefix, hcycle⟩
  · rintro ⟨s₀, hs₀, a, ha_acc, hpre, hcyc⟩
    obtain ⟨w₁, hm₁⟩ := mTr_of_reflTransGen hpre
    obtain ⟨w₂, hpos₂, hm₂⟩ := nonempty_mTr_of_transGen hcyc
    let _ : Inhabited Sym := ⟨w₂[0]'(by omega)⟩
    obtain ⟨ss_cyc, hexec_cyc, hpts_cyc⟩ :=
      LTS.OmegaExecution.flatten_mTr (ts := ωSequence.const a) (μls := ωSequence.const w₂)
        (fun _ ↦ hm₂) (fun _ ↦ hpos₂)
    have hcyc0 : ss_cyc 0 = a := by
      have := hpts_cyc 0
      simpa using this
    obtain ⟨ss_full, hexec_full, hstart_full, _, hdrop_full⟩ :=
      LTS.OmegaExecution.append hm₁ hexec_cyc hcyc0
    refine ⟨ωSequence.appendωSequence w₁ (ωSequence.const w₂).flatten, ss_full,
      ⟨by rw [hstart_full]; exact hs₀, hexec_full⟩, ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    let idx := w₁.length + N * w₂.length
    refine ⟨idx, ?_, ?_⟩
    · have : 1 ≤ w₂.length := hpos₂
      have : N ≤ N * w₂.length := Nat.le_mul_of_pos_right N this
      omega
    · have hdrop_eq : ss_full idx = ss_cyc (N * w₂.length) := by
        have := congrArg (fun seq : ωSequence S ↦ seq (N * w₂.length)) hdrop_full
        simpa [idx, ωSequence.get_drop] using this
      have hsum : (ωSequence.const w₂).cumLen N = N * w₂.length := by
        clear idx hdrop_eq
        induction N with
        | zero => simp
        | succ k ih =>
          simp only [ωSequence.cumLen, ωSequence.get_const, ih, Nat.succ_mul]
      have hpt := hpts_cyc N
      rw [hsum] at hpt
      rw [hdrop_eq, hpt]
      exact ha_acc

/-- Direct product Büchi automaton of `P.toLabelBuchi` and `ltlToBuchi φ.neg`, accepting exactly
`L(BA_P) ∩ L(BA_{¬φ})`. Since `P.toLabelBuchi` accepts every state, acceptance is simply
acceptance in the second component. -/
def productBuchi {PropVar Act S : Type*} (P : Process PropVar Act S) (φ : LTLFormula PropVar) :
    BuchiAutomaton (S × LTLBuchiState φ.neg) (Set PropVar) where
  Tr p a p' :=
    a = P.label p.1 ∧ (∃ α, P.Tr p.1 α p'.1) ∧ (ltlToBuchi φ.neg).Tr p.2 a p'.2
  start := {p | p.1 = P.init ∧ p.2 ∈ (ltlToBuchi φ.neg).start}
  accept := {p | p.2 ∈ (ltlToBuchi φ.neg).accept}

/-- The product Büchi automaton accepts precisely `L(BA_P) ∩ L(BA_{¬φ})`. -/
theorem language_productBuchi {PropVar Act S : Type*} (P : Process PropVar Act S)
    (φ : LTLFormula PropVar) :
    ωAcceptor.language (productBuchi P φ) =
      ωAcceptor.language P.toLabelBuchi ⊓ ωAcceptor.language (ltlToBuchi φ.neg) := by
  apply ωLanguage.mem_ext
  intro σ
  simp only [ωLanguage.mem_inf, mem_language]
  change (∃ ss, (productBuchi P φ).Run σ ss ∧ ∃ᶠ k in atTop, ss k ∈ (productBuchi P φ).accept) ↔
    (∃ ss₁, P.toLabelBuchi.Run σ ss₁ ∧ ∃ᶠ k in atTop, ss₁ k ∈ P.toLabelBuchi.accept) ∧
    (∃ ss₂, (ltlToBuchi φ.neg).Run σ ss₂ ∧ ∃ᶠ k in atTop, ss₂ k ∈ (ltlToBuchi φ.neg).accept)
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
    refine ⟨⟨ss.map Prod.fst, ⟨?_, fun i ↦ (P.toLabelBuchi_tr_iff).mpr ⟨(htr i).1, (htr i).2.1⟩⟩,
      ?_⟩, ⟨ss.map Prod.snd, ⟨h0.2, fun i ↦ (htr i).2.2⟩, hacc⟩⟩
    · rw [Process.toLabelBuchi_start]; exact h0.1
    · simp only [Process.toLabelBuchi_accept, Set.mem_univ, Filter.frequently_true_iff_neBot,
        Filter.atTop_neBot]
  · rintro ⟨⟨ss₁, ⟨h0₁, htr₁⟩, _⟩, ⟨ss₂, ⟨h0₂, htr₂⟩, hacc₂⟩⟩
    rw [Process.toLabelBuchi_start] at h0₁
    refine ⟨⟨fun i ↦ (ss₁ i, ss₂ i)⟩, ⟨⟨h0₁, h0₂⟩, fun i ↦ ?_⟩, hacc₂⟩
    have h1 := (P.toLabelBuchi_tr_iff).mp (htr₁ i)
    exact ⟨h1.1, h1.2, htr₂ i⟩

/-- `P ⊭ φ` if and only if the finite-state product Büchi automaton `productBuchi P φ` has an
accepting lasso. -/
theorem not_models_iff_productBuchi_lasso {PropVar Act S : Type*} [Finite S]
    (P : Process PropVar Act S) (φ : LTLFormula PropVar) :
    ¬ P.Models φ ↔
      ∃ s₀ ∈ (productBuchi P φ).start, ∃ a ∈ (productBuchi P φ).accept,
        Relation.ReflTransGen (productBuchi P φ).UnlabelledTr s₀ a ∧
        Relation.TransGen (productBuchi P φ).UnlabelledTr a a := by
  rw [P.not_models_iff_inter_nonempty, ← language_productBuchi, buchi_nonempty_iff_lasso]

/-- One BFS-frontier expansion step on a finite type `V` with Boolean adjacency `step`. -/
def frontierStep {V : Type*} [Fintype V] [DecidableEq V] (step : V → V → Bool)
    (visited : Finset V) : Finset V :=
  visited ∪ Finset.univ.filter fun y ↦ ∃ x ∈ visited, step x y = true

/-- Set of vertices reachable from `u` in at most `n` steps of `step`. -/
def reachableIn {V : Type*} [Fintype V] [DecidableEq V] (step : V → V → Bool) :
    ℕ → V → Finset V
  | 0, u => {u}
  | n + 1, u => frontierStep step (reachableIn step n u)

private lemma mem_reachableIn_imp_reflTransGen {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → V → Bool) (u : V) :
    ∀ n v, v ∈ reachableIn step n u →
      Relation.ReflTransGen (fun x y ↦ step x y = true) u v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp only [reachableIn, Finset.mem_singleton] at hv
    subst hv
    exact .refl
  | succ n ih =>
    intro v hv
    simp only [reachableIn, frontierStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    rcases hv with hprev | ⟨x, hx, hxv⟩
    · exact ih v hprev
    · exact (ih x hx).tail hxv

/-- Pigeonhole path-shortening: `v ∈ reachableIn step (Fintype.card V) u` iff `v` is reachable
from `u` via `Relation.ReflTransGen`. -/
private lemma mem_reachableIn_card_iff {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → V → Bool) (u v : V) :
    v ∈ reachableIn step (Fintype.card V) u ↔
      Relation.ReflTransGen (fun x y ↦ step x y = true) u v := by
  constructor
  · exact mem_reachableIn_imp_reflTransGen step u (Fintype.card V) v
  · intro hrt
    have hex : ∃ n, v ∈ reachableIn step n u := by
      induction hrt with
      | refl => exact ⟨0, by simp [reachableIn]⟩
      | @tail b c _ hbc ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, by
          simp only [reachableIn, frontierStep, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨b, hn, hbc⟩⟩
    classical
    let n₀ := Nat.find hex
    have hn₀ : v ∈ reachableIn step n₀ u := Nat.find_spec hex
    have hmin : ∀ k < n₀, v ∉ reachableIn step k u := fun k hk ↦ Nat.find_min hex hk
    have hle_card : n₀ ≤ Fintype.card V := by
      have hmono : ∀ k, reachableIn step k u ⊆ reachableIn step (k + 1) u := by
        intro k x hx; simp [reachableIn, frontierStep, hx]
      have hstrict : ∀ k < n₀, (reachableIn step k u).card < (reachableIn step (k + 1) u).card := by
        intro k hk
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, fun heq ↦ ?_⟩
        have hstab : ∀ r, reachableIn step (k + r) u = reachableIn step k u := by
          intro r
          induction r with
          | zero => rfl
          | succ r ihr =>
            change frontierStep step (reachableIn step (k + r) u) = reachableIn step k u
            rw [ihr]
            exact heq.symm
        have hvn : v ∈ reachableIn step k u := by
          have := hstab (n₀ - k)
          rw [show k + (n₀ - k) = n₀ by omega] at this
          rwa [← this]
        exact hmin k hk hvn
      have hcard_ge : ∀ k ≤ n₀, k + 1 ≤ (reachableIn step k u).card := by
        intro k
        induction k with
        | zero => intro _; simp [reachableIn]
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hstrict k (by omega)
          omega
      have h1 := hcard_ge n₀ le_rfl
      have h2 : (reachableIn step n₀ u).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    have hmono_le : ∀ a b, a ≤ b → reachableIn step a u ⊆ reachableIn step b u := by
      intro a b hab
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction r with
      | zero => exact Subset.rfl
      | succ r ih =>
        intro x hx
        simp [reachableIn, frontierStep, ih hx]
    exact hmono_le n₀ (Fintype.card V) hle_card hn₀

/-- Computable exhaustive accepting-lasso detector for any finite-state Büchi automaton with
decidable start/accept sets and unlabelled transition relation (`main.tex:837-843`). -/
def buchiHasLasso {S Sym : Type*} [Fintype S] [DecidableEq S]
    (B : BuchiAutomaton S Sym)
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)]
    [DecidableRel B.UnlabelledTr] : Bool :=
  let step : S → S → Bool := fun x y ↦ decide (B.UnlabelledTr x y)
  decide (∃ s₀ : S, s₀ ∈ B.start ∧
    ∃ a ∈ reachableIn step (Fintype.card S) s₀,
      a ∈ B.accept ∧ ∃ b : S, step a b = true ∧ a ∈ reachableIn step (Fintype.card S) b)

/-- Exhaustive lasso search decides finite-state Büchi automaton non-emptiness exactly. -/
theorem buchiHasLasso_eq_true_iff {S Sym : Type*} [Fintype S] [DecidableEq S]
    (B : BuchiAutomaton S Sym)
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)]
    [DecidableRel B.UnlabelledTr] :
    buchiHasLasso B = true ↔ (ωAcceptor.language B).toSet.Nonempty := by
  rw [buchi_nonempty_iff_lasso]
  simp only [buchiHasLasso, decide_eq_true_eq, mem_reachableIn_card_iff]
  constructor
  · rintro ⟨s₀, hs₀, a, hreach, ha_acc, b, hab, hba⟩
    exact ⟨s₀, hs₀, a, ha_acc, hreach, Relation.TransGen.head' hab hba⟩
  · rintro ⟨s₀, hs₀, a, ha_acc, hreach, hcyc⟩
    obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.mp hcyc
    exact ⟨s₀, hs₀, a, hreach, ha_acc, b, hab, hba⟩

/-- Exhaustive finite-state LTL model checking decision procedure
(`!buchiHasLasso (productBuchi P φ)`), returning `true` iff `P ⊨ φ` (`prop:sound-complete`). -/
noncomputable def decideModelCheck {PropVar Act S : Type*} [Fintype S] [DecidableEq S]
    (P : Process PropVar Act S) (φ : LTLFormula PropVar) : Bool := by
  classical
  exact !buchiHasLasso (productBuchi P φ)

/-- **Soundness and Completeness of Exhaustive Model Checking**: `decideModelCheck P φ = true`
if and only if `P ⊨ φ`. -/
theorem decideModelCheck_eq_true_iff {PropVar Act S : Type*} [Fintype S] [DecidableEq S]
    (P : Process PropVar Act S) (φ : LTLFormula PropVar) :
    decideModelCheck P φ = true ↔ P.Models φ := by
  classical
  change (!@buchiHasLasso _ _ _ _ (productBuchi P φ) _ _ _) = true ↔ P.Models φ
  rw [Bool.not_eq_true', Bool.eq_false_iff, not_iff_comm]
  rw [buchiHasLasso_eq_true_iff, language_productBuchi, ← Process.not_models_iff_inter_nonempty]

/-- **Counterexample soundness**: whenever `decideModelCheck P φ = false`, there exists a genuine
infinite execution run of `P` violating `φ` (`main.tex:842-843`). -/
theorem exists_counterexample_of_decideModelCheck_false {PropVar Act S : Type*}
    [Fintype S] [DecidableEq S] (P : Process PropVar Act S) (φ : LTLFormula PropVar)
    (h : decideModelCheck P φ = false) :
    ∃ ss αs, P.Run ss αs ∧ ¬ φ.ModelsWord (P.labelTrace ss) := by
  have hnot : ¬ P.Models φ := by
    intro hm
    have ht := (decideModelCheck_eq_true_iff P φ).mpr hm
    rw [h] at ht
    exact Bool.false_ne_true ht
  rw [Process.models_iff] at hnot
  push Not at hnot
  exact hnot

/-- **Theorem (`prop:sound-complete`, Drop Gadget Soundness & Completeness)**:
for any finite protocol `P` and finite message domain `M`, composing `P` with `D_ℓ(c)` yields a
finite-state system for which exhaustive analysis is sound and complete. -/
theorem tofu_drop_sound_and_complete {PropVar ChanId M S_P : Type*}
    [Fintype S_P] [DecidableEq S_P] [Finite M]
    (P : Process PropVar (ChannelAction ChanId M) S_P)
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    (hO : Disjoint P.outputs (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).outputs)
    (hAP : Disjoint P.ap (dropGadget (PropVar := PropVar) (M := M) cid ℓ done).ap)
    (φ : LTLFormula PropVar) :
    decideModelCheck (P.compose (dropGadget cid ℓ done) hO hAP) φ = true ↔
      (P.compose (dropGadget cid ℓ done) hO hAP).Models φ :=
  decideModelCheck_eq_true_iff _ φ

/-- **Theorem (`prop:sound-complete`, Replay Gadget Soundness & Completeness)**:
for any finite protocol `P` and finite message domain `M`, composing `P` with `R_ℓ(c)` yields a
finite-state system for which exhaustive analysis is sound and complete. -/
theorem tofu_replay_sound_and_complete {PropVar ChanId M S_P : Type*}
    [Fintype S_P] [DecidableEq S_P] [Fintype M] [DecidableEq M]
    (P : Process PropVar (ChannelAction ChanId M) S_P)
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    (hO : Disjoint P.outputs (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).outputs)
    (hAP : Disjoint P.ap (replayGadget (PropVar := PropVar) (M := M) cid ℓ done).ap)
    (φ : LTLFormula PropVar) :
    decideModelCheck (P.compose (replayGadget cid ℓ done) hO hAP) φ = true ↔
      (P.compose (replayGadget cid ℓ done) hO hAP).Models φ :=
  decideModelCheck_eq_true_iff _ φ

/-- **Theorem (`prop:sound-complete`, Reorder Gadget Soundness & Completeness)**:
for any finite protocol `P` and finite message domain `M`, composing `P` with `O_ℓ(c)` yields a
finite-state system for which exhaustive analysis is sound and complete. -/
theorem tofu_reorder_sound_and_complete {PropVar ChanId M S_P : Type*}
    [Fintype S_P] [DecidableEq S_P] [Fintype M] [DecidableEq M]
    (P : Process PropVar (ChannelAction ChanId M) S_P)
    (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    (hO : Disjoint P.outputs (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).outputs)
    (hAP : Disjoint P.ap (reorderGadget (PropVar := PropVar) (M := M) cid ℓ done).ap)
    (φ : LTLFormula PropVar) :
    decideModelCheck (P.compose (reorderGadget cid ℓ done) hO hAP) φ = true ↔
      (P.compose (reorderGadget cid ℓ done) hO hAP).Models φ :=
  decideModelCheck_eq_true_iff _ φ

end LassoSearch

/-! ### Theorem (`prop:composability`): Multi-Channel Gadget Composability (`main.tex:1253-1267`) -/

section Composability

/-- The three channel fault gadget families supported by Tofu. -/
inductive GadgetKind where
  /-- Drop gadget `D_ℓ(c)`. -/
  | drop
  /-- Replay gadget `R_ℓ(c)`. -/
  | replay
  /-- Reorder gadget `O_ℓ(c)`. -/
  | reorder
  deriving DecidableEq, Repr

/-- Unified state type for a channel fault gadget of kind `k` with limit `ℓ` over messages `M`. -/
@[expose] def ChannelGadgetState (M : Type u) (k : GadgetKind) (ℓ : ℕ) : Type u :=
  match k with
  | .drop => ULift (DropState ℓ)
  | .replay => ReplayState ℓ M
  | .reorder => ReorderState ℓ M

instance instFintypeChannelGadgetState {M : Type u} [Fintype M] (k : GadgetKind) (ℓ : ℕ) :
    Fintype (ChannelGadgetState M k ℓ) := by
  cases k <;> dsimp [ChannelGadgetState] <;> infer_instance

instance instDecidableEqChannelGadgetState {M : Type u} [DecidableEq M] (k : GadgetKind) (ℓ : ℕ) :
    DecidableEq (ChannelGadgetState M k ℓ) := by
  cases k <;> dsimp [ChannelGadgetState] <;> infer_instance

/-- Reindex a process along a state equivalence `e : S ≃ S'`. -/
def Process.reindex {PropVar Act S S' : Type*} (P : Process PropVar Act S) (e : S ≃ S') :
    Process PropVar Act S' where
  Tr s α s' := P.Tr (e.symm s) α (e.symm s')
  ap := P.ap
  ap_finite := P.ap_finite
  inputs := P.inputs
  inputs_finite := P.inputs_finite
  outputs := P.outputs
  outputs_finite := P.outputs_finite
  disjoint_io := P.disjoint_io
  init := e P.init
  tr_valid _ a _ h := P.tr_valid _ a _ h
  label s := P.label (e.symm s)
  label_subset _ := P.label_subset _

/-- Construct a channel fault gadget of kind `k` on channel `cid` with limit `ℓ` and label
`done`. -/
def mkChannelGadget {PropVar ChanId : Type*} {M : Type u} [Finite M]
    (k : GadgetKind) (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    Process PropVar (ChannelAction ChanId M) (ChannelGadgetState M k ℓ) :=
  match k with
  | .drop => (dropGadget cid ℓ done).reindex Equiv.ulift.symm
  | .replay => replayGadget cid ℓ done
  | .reorder => reorderGadget cid ℓ done

/-- Every action in the interface `I ∪ O` of `mkChannelGadget k cid ℓ done` targets channel
`cid`. -/
theorem chanId_eq_of_mem_mkChannelGadget_actions {PropVar ChanId : Type*} {M : Type u} [Finite M]
    (k : GadgetKind) (cid : ChanId) (ℓ : ℕ) (done : PropVar)
    {a : ChannelAction ChanId M}
    (ha : a ∈ (mkChannelGadget (PropVar := PropVar) (M := M) k cid ℓ done).inputs ∪
      (mkChannelGadget (PropVar := PropVar) (M := M) k cid ℓ done).outputs) :
    a.chanId = cid := by
  cases k with
  | drop =>
    simp only [mkChannelGadget, Process.reindex, dropGadget_inputs, dropGadget_outputs,
      Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at ha
    rcases ha with hr | rfl
    · obtain ⟨m, rfl⟩ := mem_recvActions_iff.mp hr; simp
    · simp
  | replay =>
    simp only [mkChannelGadget, replayGadget_inputs, replayGadget_outputs,
      Set.mem_union, Set.mem_singleton_iff] at ha
    rcases ha with (hp | rfl) | hs
    · obtain ⟨m, rfl⟩ := mem_peekActions_iff.mp hp; simp
    · simp
    · obtain ⟨m, rfl⟩ := mem_sendActions_iff.mp hs; simp
  | reorder =>
    simp only [mkChannelGadget, reorderGadget_inputs, reorderGadget_outputs,
      Set.mem_union, Set.mem_singleton_iff] at ha
    rcases ha with (hr | rfl) | hs
    · obtain ⟨m, rfl⟩ := mem_recvActions_iff.mp hr; simp
    · simp
    · obtain ⟨m, rfl⟩ := mem_sendActions_iff.mp hs; simp

/-- Atomic proposition set of `mkChannelGadget` is `{done}`. -/
@[simp]
theorem mkChannelGadget_ap {PropVar ChanId : Type*} {M : Type u} [Finite M]
    (k : GadgetKind) (cid : ChanId) (ℓ : ℕ) (done : PropVar) :
    (mkChannelGadget (PropVar := PropVar) (M := M) k cid ℓ done).ap = {done} := by
  cases k <;> simp [mkChannelGadget, Process.reindex]

/-- Gadgets targeting distinct channels have pairwise disjoint action sets `I ∪ O`
(`main.tex:1261-1262`). -/
theorem disjoint_actions_mkChannelGadget {PropVar ChanId : Type*} {M : Type u} [Finite M]
    {k₁ k₂ : GadgetKind} {cid₁ cid₂ : ChanId} {ℓ₁ ℓ₂ : ℕ} {done₁ done₂ : PropVar}
    (hcid : cid₁ ≠ cid₂) :
    Disjoint
      ((mkChannelGadget (PropVar := PropVar) (M := M) k₁ cid₁ ℓ₁ done₁).inputs ∪
        (mkChannelGadget (PropVar := PropVar) (M := M) k₁ cid₁ ℓ₁ done₁).outputs)
      ((mkChannelGadget (PropVar := PropVar) (M := M) k₂ cid₂ ℓ₂ done₂).inputs ∪
        (mkChannelGadget (PropVar := PropVar) (M := M) k₂ cid₂ ℓ₂ done₂).outputs) := by
  rw [Set.disjoint_left]
  intro a ha₁ ha₂
  have h1 := chanId_eq_of_mem_mkChannelGadget_actions k₁ cid₁ ℓ₁ done₁ ha₁
  have h2 := chanId_eq_of_mem_mkChannelGadget_actions k₂ cid₂ ℓ₂ done₂ ha₂
  exact hcid (h1.symm.trans h2)

/-- Gadgets targeting distinct channels have disjoint output sets. -/
theorem disjoint_outputs_mkChannelGadget {PropVar ChanId : Type*} {M : Type u} [Finite M]
    {k₁ k₂ : GadgetKind} {cid₁ cid₂ : ChanId} {ℓ₁ ℓ₂ : ℕ} {done₁ done₂ : PropVar}
    (hcid : cid₁ ≠ cid₂) :
    Disjoint
      (mkChannelGadget (PropVar := PropVar) (M := M) k₁ cid₁ ℓ₁ done₁).outputs
      (mkChannelGadget (PropVar := PropVar) (M := M) k₂ cid₂ ℓ₂ done₂).outputs :=
  (disjoint_actions_mkChannelGadget hcid).mono Set.subset_union_right Set.subset_union_right

/-- Two gadgets targeting distinct channels compose with pure interleaving and zero
synchronization constraints (`prop:composability`, `main.tex:1261-1262`). -/
theorem gadgets_compose_no_sync {PropVar ChanId : Type*} {M : Type u} [Finite M]
    {k₁ k₂ : GadgetKind} {cid₁ cid₂ : ChanId} {ℓ₁ ℓ₂ : ℕ} {done₁ done₂ : PropVar}
    (hcid : cid₁ ≠ cid₂) (hdone : done₁ ≠ done₂)
    {s s' : ChannelGadgetState M k₁ ℓ₁ × ChannelGadgetState M k₂ ℓ₂}
    {α : Option (ChannelAction ChanId M)} :
    ((mkChannelGadget (PropVar := PropVar) (M := M) k₁ cid₁ ℓ₁ done₁).compose
      (mkChannelGadget k₂ cid₂ ℓ₂ done₂)
      (disjoint_outputs_mkChannelGadget hcid)
      (by simp [hdone])).Tr s α s' ↔
      ((mkChannelGadget (PropVar := PropVar) (M := M) k₁ cid₁ ℓ₁ done₁).Tr s.1 α s'.1 ∧
          s'.2 = s.2) ∨
        ((mkChannelGadget (PropVar := PropVar) (M := M) k₂ cid₂ ℓ₂ done₂).Tr s.2 α s'.2 ∧
          s'.1 = s.1) := by
  rw [Process.compose_tr_iff]
  exact Process.composeTr_iff_pure_interleaving (disjoint_actions_mkChannelGadget hcid)

/-- **Theorem (`prop:composability`, Multi-Channel Composability)**:
any finite protocol `P` composed via asynchronous parallel composition with `n` channel fault
gadgets targeting pairwise distinct channels (with pairwise distinct `done` labels) yields a
finite-state system whose exhaustive verification is sound and complete. -/
theorem tofu_composability_sound_and_complete {PropVar ChanId : Type*}
    {M S_P : Type u} [Fintype M] [DecidableEq M] [Fintype S_P] [DecidableEq S_P]
    (P : Process PropVar (ChannelAction ChanId M) S_P)
    {n : ℕ} (kinds : Fin n → GadgetKind) (cids : Fin n → ChanId) (limits : Fin n → ℕ)
    (dones : Fin n → PropVar)
    (hcids : Function.Injective cids) (hdones : Function.Injective dones)
    (hPO : ∀ i, Disjoint P.outputs
      (mkChannelGadget (PropVar := PropVar) (M := M)
        (kinds i) (cids i) (limits i) (dones i)).outputs)
    (hPAP : ∀ i, Disjoint P.ap
      (mkChannelGadget (PropVar := PropVar) (M := M)
        (kinds i) (cids i) (limits i) (dones i)).ap)
    (φ : LTLFormula PropVar) :
    let G := fun i : Fin n ↦
      mkChannelGadget (PropVar := PropVar) (M := M) (kinds i) (cids i) (limits i) (dones i)
    let sys := composeFin P G hPO
      (fun _ _ hij ↦ disjoint_outputs_mkChannelGadget (hcids.ne hij))
      hPAP
      (fun _ _ hij ↦ by simp [G, hdones.ne hij])
    decideModelCheck sys φ = true ↔ sys.Models φ := by
  intro G sys
  exact decideModelCheck_eq_true_iff sys φ

end Composability

end Papers.arxiv_2605_01721
