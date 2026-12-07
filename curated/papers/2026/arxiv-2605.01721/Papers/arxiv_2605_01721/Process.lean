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

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.NA.BuchiInter
public import Papers.arxiv_2605_01721.LTL
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Processes, Communication Channels, Asynchronous Composition, and Process--BA Correspondence

This module formalizes Definitions `def:ba`, `def:process`, `def:channel`, `def:composition`, and
Theorem `thm:proc-ba` (with its Appendix proof) from Ginesin, von Hippel, and Nita-Rotaru,
*Automated Channel Fault Analysis with Tofu* (`arXiv:2605.01721`).

## Main definitions

* `Papers.arxiv_2605_01721.BuchiAutomaton`: alias for `Cslib.Automata.NA.Buchi` (`def:ba`).
* `Papers.arxiv_2605_01721.Process`: I/O-labeled transition system with atomic propositions,
  finite disjoint input/output action sets, initial state, silent action `τ = none`, and state
  labeling (`def:process`).
* `Papers.arxiv_2605_01721.BoundedBuf`, `Papers.arxiv_2605_01721.Channel`,
  `Papers.arxiv_2605_01721.ChannelAction`, `Papers.arxiv_2605_01721.channelProcess`: FIFO
  channel buffers, send/recv/peek/skip actions, and channel processes (`def:channel`).
* `Papers.arxiv_2605_01721.Process.compose`: asynchronous parallel composition `P ∥ Q` with
  left moves, right moves, and I/O synchronization (`def:composition`).
* `Papers.arxiv_2605_01721.Process.toBuchi`, `Papers.arxiv_2605_01721.buchiToProcess`, and
  `Papers.arxiv_2605_01721.Process.toLabelBuchi`: bidirectional Process--Büchi Automaton
  constructions (`thm:proc-ba`).

## Main results

* `Papers.arxiv_2605_01721.card_boundedBuf`: exact buffer cardinality
  `Fintype.card (BoundedBuf k M) = ∑ i ∈ Finset.range (k + 1), (Fintype.card M) ^ i`.
* `Papers.arxiv_2605_01721.Process.mem_language_toBuchi_iff` and
  `Papers.arxiv_2605_01721.mem_language_iff_buchiToProcess`: exact bidirectional trace and
  acceptance preservation (`thm:proc-ba`).
* `Papers.arxiv_2605_01721.Process.models_iff_language_le`: `P ⊨ φ` iff
  `ωAcceptor.language P.toLabelBuchi ≤ ωAcceptor.language (ltlToBuchi φ)`.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter Set

/-- A Büchi automaton `(Q, Σ, δ, Q₀, F)` (`def:ba`), directly reusing `Cslib.Automata.NA.Buchi`. -/
abbrev BuchiAutomaton := NA.Buchi

/-- A distributed protocol process `⟨AP, I, O, S, s₀, T, L⟩` (`def:process`).
Silent internal transitions `τ` are represented by `none : Option Act`, while visible input/output
actions are represented by `some a` with `a ∈ inputs ∪ outputs`. -/
@[ext]
structure Process (PropVar Act State : Type*) extends LTS State (Option Act) where
  /-- Finite set of atomic propositions `AP`. -/
  ap : Set PropVar
  /-- Finiteness of `AP`. -/
  ap_finite : ap.Finite
  /-- Finite set of input actions `I`. -/
  inputs : Set Act
  /-- Finiteness of `I`. -/
  inputs_finite : inputs.Finite
  /-- Finite set of output actions `O`. -/
  outputs : Set Act
  /-- Finiteness of `O`. -/
  outputs_finite : outputs.Finite
  /-- Disjointness of input and output action sets (`I ∩ O = ∅`). -/
  disjoint_io : Disjoint inputs outputs
  /-- Initial state `s₀ ∈ S`. -/
  init : State
  /-- Every visible transition label lies in `I ∪ O`. -/
  tr_valid : ∀ s a s', Tr s (some a) s' → a ∈ inputs ∪ outputs
  /-- State labeling function `L : S → 2^AP`. -/
  label : State → Set PropVar
  /-- Every state label is a subset of `AP`. -/
  label_subset : ∀ s, label s ⊆ ap

namespace Process

variable {PropVar Act State : Type*}

/-- Classification of a process transition as an input transition (`def:process`). -/
def IsInputTr (P : Process PropVar Act State) (s : State) (α : Option Act) (s' : State) : Prop :=
  P.Tr s α s' ∧ ∃ a ∈ P.inputs, α = some a

/-- Classification of a process transition as an output transition (`def:process`). -/
def IsOutputTr (P : Process PropVar Act State) (s : State) (α : Option Act) (s' : State) : Prop :=
  P.Tr s α s' ∧ ∃ a ∈ P.outputs, α = some a

/-- Classification of a process transition as a silent internal `τ`-transition (`def:process`). -/
def IsInternalTr (P : Process PropVar Act State) (s : State) (α : Option Act) (s' : State) : Prop :=
  P.Tr s α s' ∧ α = none

/-- An infinite execution run of process `P` starting at `P.init`. -/
def Run (P : Process PropVar Act State) (ss : ωSequence State)
    (αs : ωSequence (Option Act)) : Prop :=
  ss 0 = P.init ∧ P.OmegaExecution ss αs

/-- The infinite trace of atomic-proposition sets induced by a state sequence `ss`. -/
def labelTrace (P : Process PropVar Act State) (ss : ωSequence State) :
    ωSequence (Set PropVar) :=
  ss.map P.label

/-- Process satisfaction `P ⊨ φ`: every infinite run of `P` satisfies LTL property `φ`
(`main.tex:244-245`). -/
def Models (P : Process PropVar Act State) (φ : LTLFormula PropVar) : Prop :=
  ∀ ss αs, P.Run ss αs → φ.ModelsWord (P.labelTrace ss)

/-- Non-triviality condition: `P` admits at least one infinite run (`def:threat`). -/
def HasInfiniteRun (P : Process PropVar Act State) : Prop :=
  ∃ ss αs, P.Run ss αs

/-- Initial-state projection from a process run. -/
theorem Run.init_eq {P : Process PropVar Act State} {ss : ωSequence State}
    {αs : ωSequence (Option Act)} (h : P.Run ss αs) : ss 0 = P.init :=
  h.1

/-- Underlying `LTS.OmegaExecution` of a process run. -/
theorem Run.omegaExecution {P : Process PropVar Act State} {ss : ωSequence State}
    {αs : ωSequence (Option Act)} (h : P.Run ss αs) : P.OmegaExecution ss αs :=
  h.2

/-- Step transition at position `i` of a process run. -/
theorem Run.tr {P : Process PropVar Act State} {ss : ωSequence State}
    {αs : ωSequence (Option Act)} (h : P.Run ss αs) (i : ℕ) :
    P.Tr (ss i) (αs i) (ss (i + 1)) :=
  h.2 i

/-- Construct a `Process.Run` from initial state and infinite execution. -/
theorem Run.mk {P : Process PropVar Act State} {ss : ωSequence State}
    {αs : ωSequence (Option Act)} (h0 : ss 0 = P.init) (hexec : P.OmegaExecution ss αs) :
    P.Run ss αs :=
  ⟨h0, hexec⟩

@[simp]
theorem labelTrace_apply (P : Process PropVar Act State) (ss : ωSequence State) (i : ℕ) :
    P.labelTrace ss i = P.label (ss i) := by rfl

theorem models_iff (P : Process PropVar Act State) (φ : LTLFormula PropVar) :
    P.Models φ ↔ ∀ ss αs, P.Run ss αs → φ.ModelsWord (P.labelTrace ss) := by rfl

theorem hasInfiniteRun_iff (P : Process PropVar Act State) :
    P.HasInfiniteRun ↔ ∃ ss αs, P.Run ss αs := by rfl

/-- The finite action alphabet `I ∪ O ∪ {τ}` of a process `P`. -/
@[expose] def ActionType (P : Process PropVar Act State) : Type _ :=
  {α : Option Act // α = none ∨ ∃ a ∈ P.inputs ∪ P.outputs, α = some a}

/-- The action alphabet `I ∪ O ∪ {τ}` of any process is finite. -/
instance instFiniteActionType (P : Process PropVar Act State) : Finite P.ActionType := by
  have hfin : ({none} ∪ (some '' (P.inputs ∪ P.outputs)) : Set (Option Act)).Finite :=
    (Set.finite_singleton none).union ((P.inputs_finite.union P.outputs_finite).image some)
  have hsub : {α : Option Act | α = none ∨ ∃ a ∈ P.inputs ∪ P.outputs, α = some a} ⊆
      {none} ∪ (some '' (P.inputs ∪ P.outputs)) := by
    rintro α (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, rfl⟩
  exact (hfin.subset hsub).to_subtype

/-- Lift a transition label of `P` into `P.ActionType`. -/
def mkAction (P : Process PropVar Act State) {s s' : State} {α : Option Act}
    (htr : P.Tr s α s') : P.ActionType :=
  ⟨α, match α, htr with
    | none, _ => Or.inl rfl
    | some a, h => Or.inr ⟨a, P.tr_valid s a s' h, rfl⟩⟩

end Process

/-! ### Bounded FIFO Buffers and Channel Processes (`def:channel`) -/

/-- A FIFO buffer over message domain `M` of length at most `k` (`M^{≤ k}`, `def:channel`). -/
@[ext]
structure BoundedBuf (k : ℕ) (M : Type*) where
  /-- Underlying list of queued messages (head is next to receive). -/
  val : List M
  /-- Buffer length does not exceed the capacity `k`. -/
  length_le : val.length ≤ k
  deriving DecidableEq, Repr

namespace BoundedBuf

variable {k : ℕ} {M : Type*}

/-- The empty buffer `ε`. -/
def empty : BoundedBuf k M :=
  ⟨[], Nat.zero_le k⟩

@[simp]
theorem empty_val : (BoundedBuf.empty : BoundedBuf k M).val = [] := by
  rfl

/-- Current number of messages stored in the buffer. -/
def length (b : BoundedBuf k M) : ℕ :=
  b.val.length

/-- Append a message `m` to the tail of a buffer with spare capacity (`b · m`). -/
def snoc (b : BoundedBuf k M) (m : M) (h : b.val.length < k) : BoundedBuf k M :=
  ⟨b.val ++ [m], by simp [h]⟩

/-- Equivalence between `BoundedBuf k M` and `Σ i : Fin (k + 1), (Fin i.val → M)`. -/
def equivSigma (k : ℕ) (M : Type*) :
    BoundedBuf k M ≃ Σ i : Fin (k + 1), (Fin i.val → M) where
  toFun b := ⟨⟨b.val.length, Nat.lt_succ_of_le b.length_le⟩, fun j ↦ b.val[j.val]⟩
  invFun p := ⟨List.ofFn p.2, by simpa using Nat.le_of_lt_succ p.1.isLt⟩
  left_inv b := by
    ext : 1
    simp
  right_inv p := by
    rcases p with ⟨⟨n, hn⟩, f⟩
    refine Sigma.ext (Fin.ext (by simp)) ?_
    refine Function.hfunext (congrArg Fin List.length_ofFn) fun a b hab ↦ ?_
    have hval : a.val = b.val := (Fin.heq_ext_iff List.length_ofFn).mp hab
    simp [hval]

instance instFintype [Fintype M] : Fintype (BoundedBuf k M) :=
  Fintype.ofEquiv _ (equivSigma k M).symm

instance instFinite [Finite M] : Finite (BoundedBuf k M) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  infer_instance

/-- Exact cardinality of `Buf_k(M)`: `∑_{i=0}^k |M|^i` (`main.tex:820-821`). -/
theorem card_boundedBuf (k : ℕ) (M : Type*) [Fintype M] :
    Fintype.card (BoundedBuf k M) = ∑ i ∈ Finset.range (k + 1), (Fintype.card M) ^ i := by
  rw [Fintype.card_congr (equivSigma k M), Fintype.card_sigma]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (Fintype.card M) ^ i) (k + 1)

end BoundedBuf

/-- Actions induced by a communication channel `c` (`def:channel`, `sec:gadgets`). -/
inductive ChannelAction (ChanId Msg : Type*) where
  /-- Enqueue message `m` onto the tail of channel `cid` (`c ! m`). -/
  | send (cid : ChanId) (m : Msg)
  /-- Destructively dequeue message `m` from the head of channel `cid` (`c ? m`). -/
  | recv (cid : ChanId) (m : Msg)
  /-- Non-destructively read message `m` from the head of channel `cid` (`c ? ⟨m⟩`). -/
  | peek (cid : ChanId) (m : Msg)
  /-- Observe channel traffic without fault injection (`skip(c)`). -/
  | skip (cid : ChanId)
  deriving DecidableEq, Repr

/-- Channel identifier targeted by a `ChannelAction`. -/
def ChannelAction.chanId {ChanId Msg : Type*} : ChannelAction ChanId Msg → ChanId
  | .send cid _ => cid
  | .recv cid _ => cid
  | .peek cid _ => cid
  | .skip cid => cid

@[simp]
theorem ChannelAction.chanId_send {ChanId Msg : Type*} (cid : ChanId) (m : Msg) :
    (ChannelAction.send cid m).chanId = cid := by
  rfl

@[simp]
theorem ChannelAction.chanId_recv {ChanId Msg : Type*} (cid : ChanId) (m : Msg) :
    (ChannelAction.recv cid m).chanId = cid := by
  rfl

@[simp]
theorem ChannelAction.chanId_peek {ChanId Msg : Type*} (cid : ChanId) (m : Msg) :
    (ChannelAction.peek cid m).chanId = cid := by
  rfl

@[simp]
theorem ChannelAction.chanId_skip {ChanId Msg : Type*} (cid : ChanId) :
    (ChannelAction.skip (Msg := Msg) cid).chanId = cid := by
  rfl

/-- A typed FIFO communication channel `c = (M, k)` with identifier `cid` (`def:channel`). -/
@[ext]
structure Channel (ChanId Msg : Type*) where
  /-- Channel identifier. -/
  id : ChanId
  /-- FIFO buffer capacity `k ∈ ℕ`. -/
  capacity : ℕ

instance {ChanId Msg : Type*} [DecidableEq ChanId] : DecidableEq (Channel ChanId Msg)
  | ⟨i₁, c₁⟩, ⟨i₂, c₂⟩ =>
    if hi : i₁ = i₂ then
      if hc : c₁ = c₂ then isTrue (by subst hi hc; rfl)
      else isFalse (fun h => hc (by cases h; rfl))
    else isFalse (fun h => hi (by cases h; rfl))

instance {ChanId Msg : Type*} [Repr ChanId] : Repr (Channel ChanId Msg) where
  reprPrec c _ :=
    Std.Format.bracket "{ "
      ("id := " ++ repr c.id ++ ", capacity := " ++ repr c.capacity)
      " }"

/-- Set of send actions `Send(c) = { c ! m | m ∈ M }` (`def:channel`). -/
def sendActions {ChanId Msg : Type*} (cid : ChanId) : Set (ChannelAction ChanId Msg) :=
  Set.range (ChannelAction.send cid)

/-- Set of receive actions `Recv(c) = { c ? m | m ∈ M }` (`def:channel`). -/
def recvActions {ChanId Msg : Type*} (cid : ChanId) : Set (ChannelAction ChanId Msg) :=
  Set.range (ChannelAction.recv cid)

/-- Set of peek actions `Peek(c) = { c ? ⟨m⟩ | m ∈ M }` (`def:channel`). -/
def peekActions {ChanId Msg : Type*} (cid : ChanId) : Set (ChannelAction ChanId Msg) :=
  Set.range (ChannelAction.peek cid)

theorem mem_sendActions_iff {ChanId Msg : Type*} {cid : ChanId} {a : ChannelAction ChanId Msg} :
    a ∈ sendActions cid ↔ ∃ m, ChannelAction.send cid m = a :=
  Iff.rfl

theorem mem_recvActions_iff {ChanId Msg : Type*} {cid : ChanId} {a : ChannelAction ChanId Msg} :
    a ∈ recvActions cid ↔ ∃ m, ChannelAction.recv cid m = a :=
  Iff.rfl

theorem mem_peekActions_iff {ChanId Msg : Type*} {cid : ChanId} {a : ChannelAction ChanId Msg} :
    a ∈ peekActions cid ↔ ∃ m, ChannelAction.peek cid m = a :=
  Iff.rfl

theorem send_mem_sendActions {ChanId Msg : Type*} (cid : ChanId) (m : Msg) :
    ChannelAction.send cid m ∈ sendActions cid :=
  ⟨m, rfl⟩

theorem recv_mem_recvActions {ChanId Msg : Type*} (cid : ChanId) (m : Msg) :
    ChannelAction.recv cid m ∈ recvActions cid :=
  ⟨m, rfl⟩

theorem peek_mem_peekActions {ChanId Msg : Type*} (cid : ChanId) (m : Msg) :
    ChannelAction.peek cid m ∈ peekActions cid :=
  ⟨m, rfl⟩

theorem finite_sendActions {ChanId Msg : Type*} [Finite Msg] (cid : ChanId) :
    (sendActions (Msg := Msg) cid).Finite :=
  Set.finite_range _

theorem finite_recvActions {ChanId Msg : Type*} [Finite Msg] (cid : ChanId) :
    (recvActions (Msg := Msg) cid).Finite :=
  Set.finite_range _

theorem finite_peekActions {ChanId Msg : Type*} [Finite Msg] (cid : ChanId) :
    (peekActions (Msg := Msg) cid).Finite :=
  Set.finite_range _

/-- Transition relation of the FIFO channel process for `c = (M, k)` (`def:channel`). -/
@[expose] def channelTr {ChanId Msg : Type*} (c : Channel ChanId Msg) :
    BoundedBuf c.capacity Msg → Option (ChannelAction ChanId Msg) →
      BoundedBuf c.capacity Msg → Prop
  | b, some (.send cid m), b' => cid = c.id ∧ b.val.length < c.capacity ∧ b'.val = b.val ++ [m]
  | b, some (.recv cid m), b' => cid = c.id ∧ b.val = m :: b'.val
  | b, some (.peek cid m), b' => cid = c.id ∧ (∃ rest, b.val = m :: rest) ∧ b' = b
  | _, _, _ => False

/-- A communication channel `c = (M, k)` modeled as a `Process` with `AP = ∅`,
`I = Send(c)`, and `O = Recv(c) ∪ Peek(c)` (`def:channel`, `main.tex:437,459`). -/
def channelProcess {PropVar ChanId Msg : Type*} [Finite Msg] (c : Channel ChanId Msg) :
    Process PropVar (ChannelAction ChanId Msg) (BoundedBuf c.capacity Msg) where
  Tr := channelTr c
  ap := ∅
  ap_finite := Set.finite_empty
  inputs := sendActions c.id
  inputs_finite := finite_sendActions c.id
  outputs := recvActions c.id ∪ peekActions c.id
  outputs_finite := (finite_recvActions c.id).union (finite_peekActions c.id)
  disjoint_io := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ (⟨m', hm⟩ | ⟨m', hm⟩) <;> cases hm
  init := BoundedBuf.empty
  tr_valid := by
    intro s a s' htr
    cases a with
    | send cid m =>
      rcases htr with ⟨rfl, _, _⟩
      exact Or.inl ⟨m, rfl⟩
    | recv cid m =>
      rcases htr with ⟨rfl, _⟩
      exact Or.inr (Or.inl ⟨m, rfl⟩)
    | peek cid m =>
      rcases htr with ⟨rfl, _, _⟩
      exact Or.inr (Or.inr ⟨m, rfl⟩)
    | skip cid => exact False.elim htr
  label _ := ∅
  label_subset _ := subset_rfl

@[simp]
theorem channelProcess_ap {PropVar ChanId Msg : Type*} [Finite Msg] (c : Channel ChanId Msg) :
    (channelProcess (PropVar := PropVar) c).ap = ∅ := by
  rfl

@[simp]
theorem channelProcess_inputs {PropVar ChanId Msg : Type*} [Finite Msg] (c : Channel ChanId Msg) :
    (channelProcess (PropVar := PropVar) c).inputs = sendActions c.id := by
  rfl

@[simp]
theorem channelProcess_outputs {PropVar ChanId Msg : Type*} [Finite Msg] (c : Channel ChanId Msg) :
    (channelProcess (PropVar := PropVar) c).outputs = recvActions c.id ∪ peekActions c.id := by
  rfl

@[simp]
theorem channelProcess_init {PropVar ChanId Msg : Type*} [Finite Msg] (c : Channel ChanId Msg) :
    (channelProcess (PropVar := PropVar) c).init = BoundedBuf.empty := by
  rfl

@[simp]
theorem channelProcess_label {PropVar ChanId Msg : Type*} [Finite Msg] (c : Channel ChanId Msg)
    (b : BoundedBuf c.capacity Msg) :
    (channelProcess (PropVar := PropVar) c).label b = ∅ := by
  rfl

theorem channelProcess_tr_iff {PropVar ChanId Msg : Type*} [Finite Msg] (c : Channel ChanId Msg)
    (b b' : BoundedBuf c.capacity Msg) (α : Option (ChannelAction ChanId Msg)) :
    (channelProcess (PropVar := PropVar) c).Tr b α b' ↔ channelTr c b α b' :=
  Iff.rfl

/-! ### Asynchronous Composition (`def:composition`) -/

namespace Process

variable {PropVar Act S₁ S₂ : Type*}

/-- Transition relation `T_∥` of asynchronous parallel composition `P ∥ Q` (`def:composition`). -/
def composeTr (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    (s : S₁ × S₂) (α : Option Act) (s' : S₁ × S₂) : Prop :=
  (P.Tr s.1 α s'.1 ∧ s'.2 = s.2 ∧ ∀ a, α = some a → a ∉ Q.inputs ∪ Q.outputs) ∨
  (Q.Tr s.2 α s'.2 ∧ s'.1 = s.1 ∧ ∀ a, α = some a → a ∉ P.inputs ∪ P.outputs) ∨
  (∃ a, α = some a ∧ a ∈ (P.outputs ∩ Q.inputs) ∪ (Q.outputs ∩ P.inputs) ∧
    P.Tr s.1 (some a) s'.1 ∧ Q.Tr s.2 (some a) s'.2)

/-- Asynchronous parallel composition `P ∥ Q` of processes with disjoint outputs and disjoint
atomic proposition sets (`def:composition`). -/
def compose (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    (_hO : Disjoint P.outputs Q.outputs) (_hAP : Disjoint P.ap Q.ap) :
    Process PropVar Act (S₁ × S₂) where
  Tr := composeTr P Q
  ap := P.ap ∪ Q.ap
  ap_finite := P.ap_finite.union Q.ap_finite
  inputs := (P.inputs ∪ Q.inputs) \ (P.outputs ∪ Q.outputs)
  inputs_finite := (P.inputs_finite.union Q.inputs_finite).sdiff
  outputs := P.outputs ∪ Q.outputs
  outputs_finite := P.outputs_finite.union Q.outputs_finite
  disjoint_io := disjoint_sdiff_self_left
  init := (P.init, Q.init)
  tr_valid := by
    intro s a s' htr
    rw [Set.sdiff_union_self]
    rcases htr with ⟨hp, _, _⟩ | ⟨hq, _, _⟩ | ⟨a', ha', hsync, _, _⟩
    · rcases P.tr_valid s.1 a s'.1 hp with hi | ho
      · exact Or.inl (Or.inl hi)
      · exact Or.inr (Or.inl ho)
    · rcases Q.tr_valid s.2 a s'.2 hq with hi | ho
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inr ho)
    · cases ha'
      rcases hsync with ⟨ho, _⟩ | ⟨ho, _⟩
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)
  label s := P.label s.1 ∪ Q.label s.2
  label_subset s := Set.union_subset_union (P.label_subset s.1) (Q.label_subset s.2)

@[simp]
theorem compose_ap (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    (hO : Disjoint P.outputs Q.outputs) (hAP : Disjoint P.ap Q.ap) :
    (P.compose Q hO hAP).ap = P.ap ∪ Q.ap := by rfl

@[simp]
theorem compose_inputs (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    (hO : Disjoint P.outputs Q.outputs) (hAP : Disjoint P.ap Q.ap) :
    (P.compose Q hO hAP).inputs = (P.inputs ∪ Q.inputs) \ (P.outputs ∪ Q.outputs) := by rfl

@[simp]
theorem compose_outputs (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    (hO : Disjoint P.outputs Q.outputs) (hAP : Disjoint P.ap Q.ap) :
    (P.compose Q hO hAP).outputs = P.outputs ∪ Q.outputs := by rfl

@[simp]
theorem compose_init (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    (hO : Disjoint P.outputs Q.outputs) (hAP : Disjoint P.ap Q.ap) :
    (P.compose Q hO hAP).init = (P.init, Q.init) := by rfl

@[simp]
theorem compose_label (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    (hO : Disjoint P.outputs Q.outputs) (hAP : Disjoint P.ap Q.ap) (s : S₁ × S₂) :
    (P.compose Q hO hAP).label s = P.label s.1 ∪ Q.label s.2 := by rfl

theorem compose_tr_iff (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    (hO : Disjoint P.outputs Q.outputs) (hAP : Disjoint P.ap Q.ap)
    {s s' : S₁ × S₂} {α : Option Act} :
    (P.compose Q hO hAP).Tr s α s' ↔ composeTr P Q s α s' := by rfl

theorem composeTr_iff (P : Process PropVar Act S₁) (Q : Process PropVar Act S₂)
    {s s' : S₁ × S₂} {α : Option Act} :
    composeTr P Q s α s' ↔
      (P.Tr s.1 α s'.1 ∧ s'.2 = s.2 ∧ ∀ a, α = some a → a ∉ Q.inputs ∪ Q.outputs) ∨
      (Q.Tr s.2 α s'.2 ∧ s'.1 = s.1 ∧ ∀ a, α = some a → a ∉ P.inputs ∪ P.outputs) ∨
      (∃ a, α = some a ∧ a ∈ (P.outputs ∩ Q.inputs) ∪ (Q.outputs ∩ P.inputs) ∧
        P.Tr s.1 (some a) s'.1 ∧ Q.Tr s.2 (some a) s'.2) := by rfl

/-- Silent `τ`-transitions of `P` are always local left moves in `P ∥ Q` (`main.tex:379-382`). -/
theorem compose_tau_left {P : Process PropVar Act S₁} {Q : Process PropVar Act S₂}
    {hO : Disjoint P.outputs Q.outputs} {hAP : Disjoint P.ap Q.ap}
    {s₁ s₁' : S₁} {s₂ : S₂} (htr : P.Tr s₁ none s₁') :
    (P.compose Q hO hAP).Tr (s₁, s₂) none (s₁', s₂) :=
  Or.inl ⟨htr, rfl, fun _ h ↦ by cases h⟩

/-- Silent `τ`-transitions of `Q` are always local right moves in `P ∥ Q` (`main.tex:379-382`). -/
theorem compose_tau_right {P : Process PropVar Act S₁} {Q : Process PropVar Act S₂}
    {hO : Disjoint P.outputs Q.outputs} {hAP : Disjoint P.ap Q.ap}
    {s₁ : S₁} {s₂ s₂' : S₂} (htr : Q.Tr s₂ none s₂') :
    (P.compose Q hO hAP).Tr (s₁, s₂) none (s₁, s₂') :=
  Or.inr (Or.inl ⟨htr, rfl, fun _ h ↦ by cases h⟩)

/-- When `P` and `Q` have pairwise disjoint action sets `(I_P ∪ O_P) ∩ (I_Q ∪ O_Q) = ∅`,
asynchronous composition introduces no synchronization constraints: every transition is purely
a left move or a right move (`main.tex:1261-1262`). -/
theorem composeTr_iff_pure_interleaving {P : Process PropVar Act S₁} {Q : Process PropVar Act S₂}
    (hact : Disjoint (P.inputs ∪ P.outputs) (Q.inputs ∪ Q.outputs))
    {s s' : S₁ × S₂} {α : Option Act} :
    composeTr P Q s α s' ↔ (P.Tr s.1 α s'.1 ∧ s'.2 = s.2) ∨ (Q.Tr s.2 α s'.2 ∧ s'.1 = s.1) := by
  constructor
  · rintro (⟨hp, h2, _⟩ | ⟨hq, h1, _⟩ | ⟨a, _, hsync, _, _⟩)
    · exact Or.inl ⟨hp, h2⟩
    · exact Or.inr ⟨hq, h1⟩
    · rcases hsync with ⟨hoP, hiQ⟩ | ⟨hoQ, hiP⟩
      · exact (Set.disjoint_left.mp hact (Or.inr hoP) (Or.inl hiQ)).elim
      · exact (Set.disjoint_left.mp hact (Or.inl hiP) (Or.inr hoQ)).elim
  · rintro (⟨hp, h2⟩ | ⟨hq, h1⟩)
    · refine Or.inl ⟨hp, h2, fun a ha ↦ ?_⟩
      subst ha
      exact Set.disjoint_left.mp hact (P.tr_valid s.1 a s'.1 hp)
    · refine Or.inr (Or.inl ⟨hq, h1, fun a ha ↦ ?_⟩)
      subst ha
      exact Set.disjoint_right.mp hact (Q.tr_valid s.2 a s'.2 hq)

/-! ### Process--Büchi Automaton Correspondence (`thm:proc-ba`) -/

/-- Forward mapping (`thm:proc-ba`, `main.tex:1204-1213`): given a process `P` and acceptance
proposition `p`, construct the Büchi automaton `B = (S, I ∪ O ∪ {τ}, T, {s₀}, {s | p ∈ L(s)})`. -/
def toBuchi (P : Process PropVar Act S₁) (p : PropVar) :
    BuchiAutomaton S₁ P.ActionType where
  Tr s α s' := P.Tr s α.val s'
  start := {P.init}
  accept := {s | p ∈ P.label s}

/-- **Theorem (`thm:proc-ba`, Forward Mapping)**: an action sequence `w` is accepted by
`P.toBuchi p` if and only if `P` has an infinite run executing `w` that satisfies `G F p`. -/
theorem mem_language_toBuchi_iff (P : Process PropVar Act S₁) (p : PropVar)
    (w : ωSequence P.ActionType) :
    w ∈ ωAcceptor.language (P.toBuchi p) ↔
      ∃ ss, P.Run ss (w.map Subtype.val) ∧
        (LTLFormula.always (.eventually (.atom p))).ModelsWord (P.labelTrace ss) := by
  rw [mem_language]
  change (∃ ss, (P.toBuchi p).Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ (P.toBuchi p).accept) ↔ _
  simp only [Run, LTLFormula.modelsWord_iff, LTLFormula.sat_always_eventually_iff,
    LTLFormula.sat_atom_iff, labelTrace, ωSequence.get_map]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
    exact ⟨ss, ⟨h0, fun i ↦ htr i⟩, hacc⟩
  · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
    exact ⟨ss, ⟨h0, fun i ↦ htr i⟩, hacc⟩

/-- State-label Büchi automaton induced by a process `P` over alphabet `Set PropVar`, accepting
precisely the set of infinite label traces of `P`. -/
def toLabelBuchi (P : Process PropVar Act S₁) : BuchiAutomaton S₁ (Set PropVar) where
  Tr s a s' := a = P.label s ∧ ∃ α, P.Tr s α s'
  start := {P.init}
  accept := Set.univ

@[simp]
theorem toLabelBuchi_start (P : Process PropVar Act S₁) :
    P.toLabelBuchi.start = {P.init} := by rfl

@[simp]
theorem toLabelBuchi_accept (P : Process PropVar Act S₁) :
    P.toLabelBuchi.accept = Set.univ := by rfl

theorem toLabelBuchi_tr_iff (P : Process PropVar Act S₁) {s s' : S₁} {a : Set PropVar} :
    P.toLabelBuchi.Tr s a s' ↔ a = P.label s ∧ ∃ α, P.Tr s α s' := by rfl

/-- The language of `P.toLabelBuchi` consists of exactly the label traces of infinite runs of
`P`. -/
theorem mem_language_toLabelBuchi_iff (P : Process PropVar Act S₁)
    (σ : ωSequence (Set PropVar)) :
    σ ∈ ωAcceptor.language P.toLabelBuchi ↔ ∃ ss αs, P.Run ss αs ∧ P.labelTrace ss = σ := by
  rw [mem_language]
  change (∃ ss, P.toLabelBuchi.Run σ ss ∧ ∃ᶠ k in atTop, ss k ∈ P.toLabelBuchi.accept) ↔ _
  simp only [toLabelBuchi, Set.mem_univ, Filter.frequently_true_iff_neBot, Filter.atTop_neBot,
    and_true, Run, labelTrace]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩⟩
    have hlab : ∀ i, σ i = P.label (ss i) := fun i ↦ (htr i).1
    have hex : ∀ i, ∃ α, P.Tr (ss i) α (ss (i + 1)) := fun i ↦ (htr i).2
    refine ⟨ss, ⟨fun i ↦ (hex i).choose⟩, ⟨h0, fun i ↦ (hex i).choose_spec⟩, ?_⟩
    apply ωSequence.ext
    intro i
    exact (hlab i).symm
  · rintro ⟨ss, αs, ⟨h0, htr⟩, hσ⟩
    refine ⟨ss, ⟨h0, fun i ↦ ⟨?_, αs i, htr i⟩⟩⟩
    rw [← hσ]
    rfl

/-- Process verification `P ⊨ φ` reduces exactly to Büchi automaton language inclusion
`L(BA_P) ⊆ L(BA_φ)` (`main.tex:486-491`, `main.tex:1175-1182`). -/
theorem models_iff_language_le (P : Process PropVar Act S₁) (φ : LTLFormula PropVar) :
    P.Models φ ↔ ωAcceptor.language P.toLabelBuchi ≤ ωAcceptor.language (ltlToBuchi φ) := by
  rw [language_ltlToBuchi, ωLanguage.le_def]
  constructor
  · intro hmod σ hσ
    obtain ⟨ss, αs, hrun, rfl⟩ := (P.mem_language_toLabelBuchi_iff σ).mp hσ
    exact (φ.mem_language_iff _).mpr (hmod ss αs hrun)
  · intro hle ss αs hrun
    have hmem : P.labelTrace ss ∈ (ωAcceptor.language P.toLabelBuchi).toSet :=
      (P.mem_language_toLabelBuchi_iff _).mpr ⟨ss, αs, hrun, rfl⟩
    exact (φ.mem_language_iff _).mp (hle hmem)

/-- Process violation `P ⊭ φ` reduces exactly to non-emptiness of the Büchi intersection
`L(BA_P) ∩ L(BA_{¬φ}) ≠ ∅` (`main.tex:279-281`, `main.tex:1176-1182`). -/
theorem not_models_iff_inter_nonempty (P : Process PropVar Act S₁) (φ : LTLFormula PropVar) :
    ¬ P.Models φ ↔
      (ωAcceptor.language P.toLabelBuchi ⊓
        ωAcceptor.language (ltlToBuchi φ.neg)).toSet.Nonempty := by
  rw [P.models_iff_language_le, language_ltlToBuchi, language_ltlToBuchi, LTLFormula.language_neg,
    ωLanguage.le_def, Set.not_subset]
  simp only [ωLanguage.inf_def, ωLanguage.compl_def, Set.Nonempty, Set.mem_inter_iff,
    Set.mem_compl_iff]

end Process

/-- Transition relation for the backward BA-to-Process construction (`thm:proc-ba`,
`main.tex:1215-1224`). -/
private def buchiToProcessTr {Q Sym : Type*} (B : BuchiAutomaton Q Sym) :
    Option Q → Option Sym → Option Q → Prop
  | none, none, some q => q ∈ B.start
  | some q, some a, some q' => B.Tr q a q'
  | _, _, _ => False

/-- Backward mapping (`thm:proc-ba`, `main.tex:1215-1224`): given a Büchi automaton
`B = (Q, Sym, δ, Q₀, F)` with finite alphabet `Sym`, construct a process on `Option Q` (`Q ∪ {s₀'}`)
with `I = Sym`, `O = ∅`, `AP = {accept}` (`Unit`), silent initial transitions `s₀' —τ→ q` for
`q ∈ Q₀`, and `L(q) = {accept}` iff `q ∈ F`. -/
def buchiToProcess {Q Sym : Type*} [Finite Sym] (B : BuchiAutomaton Q Sym) :
    Process Unit Sym (Option Q) where
  Tr := buchiToProcessTr B
  ap := Set.univ
  ap_finite := Set.finite_univ
  inputs := Set.univ
  inputs_finite := Set.finite_univ
  outputs := ∅
  outputs_finite := Set.finite_empty
  disjoint_io := disjoint_bot_right
  init := none
  tr_valid _ _ _ _ := Or.inl trivial
  label s := match s with
    | none => ∅
    | some q => { _u | q ∈ B.accept }
  label_subset _ := Set.subset_univ _

/-- **Theorem (`thm:proc-ba`, Backward Mapping)**: an infinite word `w` is accepted by Büchi
automaton `B` if and only if `buchiToProcess B` has an infinite run executing
`ωSequence.cons none (w.map some)` whose label trace satisfies `G F accept`. -/
theorem mem_language_iff_buchiToProcess {Q Sym : Type*} [Finite Sym] (B : BuchiAutomaton Q Sym)
    (w : ωSequence Sym) :
    w ∈ ωAcceptor.language B ↔
      ∃ ss, (buchiToProcess B).Run ss (ωSequence.cons none (w.map some)) ∧
        (LTLFormula.always (.eventually (.atom ()))).ModelsWord
          ((buchiToProcess B).labelTrace ss) := by
  rw [mem_language]
  change (∃ qs, B.Run w qs ∧ ∃ᶠ k in atTop, qs k ∈ B.accept) ↔ _
  simp only [Process.Run, LTLFormula.modelsWord_iff, LTLFormula.sat_always_eventually_iff,
    LTLFormula.sat_atom_iff, Process.labelTrace, ωSequence.get_map]
  constructor
  · rintro ⟨qs, ⟨h0, htr⟩, hacc⟩
    let ss : ωSequence (Option Q) := ωSequence.cons none (qs.map some)
    refine ⟨ss, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      cases i with
      | zero => exact h0
      | succ k => exact htr k
    · rw [Filter.frequently_atTop] at hacc ⊢
      intro n
      obtain ⟨m, hmn, hm⟩ := hacc n
      refine ⟨m + 1, by omega, ?_⟩
      exact hm
  · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
    have hsome : ∀ k, ∃ q, ss (k + 1) = some q := by
      intro k
      have hk := htr k
      cases hs : ss (k + 1) with
      | none =>
        rw [hs] at hk
        cases hprev : ss k <;> rw [hprev] at hk <;>
          cases hact : (ωSequence.cons none (w.map some)) k <;>
          rw [hact] at hk <;> exact False.elim hk
      | some q => exact ⟨q, rfl⟩
    let qs : ωSequence Q := ⟨fun k ↦ (hsome k).choose⟩
    have hss : ∀ k, ss (k + 1) = some (qs k) := fun k ↦ (hsome k).choose_spec
    refine ⟨qs, ⟨?_, ?_⟩, ?_⟩
    · have htr0 := htr 0
      rw [h0, hss 0] at htr0
      exact htr0
    · intro k
      have htrk := htr (k + 1)
      rw [hss k, hss (k + 1)] at htrk
      exact htrk
    · rw [Filter.frequently_atTop] at hacc ⊢
      intro n
      obtain ⟨m, hmn, hm⟩ := hacc (n + 1)
      refine ⟨m - 1, by omega, ?_⟩
      have hsm : ss m = some (qs (m - 1)) := by
        have := hss (m - 1)
        rwa [show m - 1 + 1 = m by omega] at this
      rw [hsm] at hm
      exact hm

/-- Every infinite run of `buchiToProcess B` starts with a `τ`-transition followed solely by
visible `some`-transitions, corresponding 1-to-1 to a run of `B`. -/
theorem buchiToProcess_run_action_form {Q Sym : Type*} [Finite Sym] (B : BuchiAutomaton Q Sym)
    {ss : ωSequence (Option Q)} {αs : ωSequence (Option Sym)}
    (hrun : (buchiToProcess B).Run ss αs) :
    αs 0 = none ∧ ∀ k, ∃ a, αs (k + 1) = some a := by
  have htr0 := hrun.2 0
  rw [hrun.1] at htr0
  have ha0 : αs 0 = none := by
    cases ha : αs 0 with
    | none => rfl
    | some a =>
      rw [ha] at htr0
      cases hs1 : ss 1 <;> rw [hs1] at htr0 <;> exact False.elim htr0
  have hsome : ∀ k, ∃ q, ss (k + 1) = some q := by
    intro k
    have hk := hrun.2 k
    cases hs : ss (k + 1) with
    | none =>
      rw [hs] at hk
      cases hprev : ss k <;> rw [hprev] at hk <;> cases hact : αs k <;>
        rw [hact] at hk <;> exact False.elim hk
    | some q => exact ⟨q, rfl⟩
  refine ⟨ha0, fun k ↦ ?_⟩
  obtain ⟨q, hq⟩ := hsome k
  obtain ⟨q', hq'⟩ := hsome (k + 1)
  have htrk := hrun.2 (k + 1)
  rw [hq, hq'] at htrk
  cases ha : αs (k + 1) with
  | none => rw [ha] at htrk; exact False.elim htrk
  | some a => exact ⟨a, rfl⟩

end Papers.arxiv_2605_01721
