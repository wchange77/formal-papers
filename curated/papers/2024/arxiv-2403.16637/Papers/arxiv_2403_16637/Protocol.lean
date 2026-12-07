module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Praveen, Raghavendra Ramesh, Isaac
   Doidge, "Formally Verifying the Safety of Pipelined Moonshot Consensus Protocol",
   arXiv:2403.16637, https://arxiv.org/abs/2403.16637. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
public import Mathlib.Logic.Function.Basic
public import Papers.arxiv_2403_16637.Blockchain

/-!
# Pipelined Moonshot Protocol State Machine and Quorum Model

This module formalizes the Pipelined Moonshot BFT consensus protocol as presented in M. Praveen,
Raghavendra Ramesh, and Isaac Doidge, *Formally Verifying the Safety of Pipelined Moonshot
Consensus Protocol* (`arXiv:2403.16637`, Section 3 Figure 1, Section 4.1–4.2, and Appendix A).

Quorum systems are represented directly by `Cslib.Distributed.ByzantineQuorum.QuorumSystem` from
`CslibFrontier`, connecting the abstract quorum intersection property of Section 4.1 to the
concrete Byzantine threshold bound `3 * f < |P|` (and `n = 3 * f + 1`, quorum size `2 * f + 1`)
via `Cslib.Distributed.ByzantineQuorum.isThresholdDisseminationQuorumSystem_thresholdQuorums_sub`.

## Main definitions

* `Papers.arxiv_2403_16637.HasQuorumIntersection`: abstract quorum intersection property
  (`arXiv:2403.16637`, Section 4.1): any two quorums share at least one honest validator.
* `Papers.arxiv_2403_16637.VoteKind`, `QuorumCert`, `TimeoutMsg`, `TimeoutCert`, `HighestQC`,
  `MoonshotMsg`: protocol certificates and authenticated network messages (`proposeNormal`,
  `proposeFallback`, `proposeOpt`, `vote` across distinct vote kinds, and `timeout`).
* `Papers.arxiv_2403_16637.ValidatorState`, `MoonshotState`, `initMoonshotState`,
  `sendPrepareNCondition`, `MoonshotAction`, `moonshotStep`, `MoonshotReachable`: ghost-free
  asynchronous transition system faithfully implementing Figure 1 and Appendix A Table 2
  (`qcProcessing`, `optProposalProcessing`, `normalProposalProcessing`,
  `fallbackProposalProcessing`, `timerExpire`, `timeoutSync`, `tcProcessing`, `proposeNormal`,
  `proposeFallback`, `directCommit`, and Byzantine `byzSend`).
* `Papers.arxiv_2403_16637.localBlockchain`, `BlockchainPrefix`, `executeBlockchain`:
  validator committed blockchain, IVy's three-clause `blockchain_prefix` relation (Section 4.2),
  and deterministic SMR execution over committed blocks.

## Main results

* `Papers.arxiv_2403_16637.hasQuorumIntersection_of_thresholdDissemination`,
  `hasQuorumIntersection_thresholdQuorums_sub`, `hasQuorumIntersection_three_f_plus_one`:
  bridge theorems from `CslibFrontier`'s threshold dissemination quorum systems to
  `HasQuorumIntersection`.
-/

public section

namespace Papers.arxiv_2403_16637

open Cslib.Distributed.ByzantineQuorum

/-! ### Quorum intersection and Byzantine threshold bridges -/

/-- The quorum intersection property (`arXiv:2403.16637`, Section 4.1): any two quorums in `qs`
contain at least one common honest validator outside the Byzantine set `F`. -/
@[expose] def HasQuorumIntersection {P : Type*} [DecidableEq P]
    (qs : QuorumSystem P) (F : Finset P) : Prop :=
  ∀ Q₁ ∈ qs.quorums, ∀ Q₂ ∈ qs.quorums, ((Q₁ ∩ Q₂) \ F).Nonempty

/-- Under `HasQuorumIntersection`, any two quorums share an honest validator `p ∉ F`. -/
theorem HasQuorumIntersection.exists_honest_inter {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {F : Finset P} (hqi : HasQuorumIntersection qs F)
    {Q₁ Q₂ : Finset P} (hQ₁ : Q₁ ∈ qs.quorums) (hQ₂ : Q₂ ∈ qs.quorums) :
    ∃ p : P, p ∈ Q₁ ∧ p ∈ Q₂ ∧ p ∉ F := by
  obtain ⟨p, hp⟩ := hqi Q₁ hQ₁ Q₂ hQ₂
  rw [Finset.mem_sdiff, Finset.mem_inter] at hp
  exact ⟨p, hp.1.1, hp.1.2, hp.2⟩

/-- Under `HasQuorumIntersection`, every quorum contains at least one honest validator `p ∉ F`. -/
theorem HasQuorumIntersection.exists_honest_mem {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {F : Finset P} (hqi : HasQuorumIntersection qs F)
    {Q : Finset P} (hQ : Q ∈ qs.quorums) :
    ∃ p : P, p ∈ Q ∧ p ∉ F := by
  obtain ⟨p, hp, _, hpF⟩ := hqi.exists_honest_inter hQ hQ
  exact ⟨p, hp, hpF⟩

/-- Every `f`-threshold dissemination quorum system from `CslibFrontier` satisfies
`HasQuorumIntersection` for any fault set `F` of cardinality at most `f`. -/
theorem hasQuorumIntersection_of_thresholdDissemination {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {f : ℕ} {F : Finset P}
    (hqs : qs.IsThresholdDisseminationQuorumSystem f) (hF : F.card ≤ f) :
    HasQuorumIntersection qs F :=
  fun Q₁ hQ₁ Q₂ hQ₂ => hqs.2 Q₁ hQ₁ Q₂ hQ₂ F hF

/-- For any finite validator set `P` with `3 * f < Fintype.card P` and `F.card ≤ f`, the
`(|P| - f)`-threshold quorum system satisfies `HasQuorumIntersection`. -/
theorem hasQuorumIntersection_thresholdQuorums_sub {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {F : Finset P} (hn : 3 * f < Fintype.card P) (hF : F.card ≤ f) :
    HasQuorumIntersection (thresholdQuorums P (Fintype.card P - f)) F :=
  hasQuorumIntersection_of_thresholdDissemination
    (isThresholdDisseminationQuorumSystem_thresholdQuorums_sub hn) hF

/-- Specialization to the paper's `n = 3 * f + 1` convention (`arXiv:2403.16637`, Section 3):
subsets of size at least `2 * f + 1` satisfy `HasQuorumIntersection` whenever `F.card ≤ f`. -/
theorem hasQuorumIntersection_three_f_plus_one {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {F : Finset P} (hn : Fintype.card P = 3 * f + 1) (hF : F.card ≤ f) :
    HasQuorumIntersection (thresholdQuorums P (2 * f + 1)) F := by
  have hsub : Fintype.card P - f = 2 * f + 1 := by omega
  rw [← hsub]
  exact hasQuorumIntersection_thresholdQuorums_sub (by omega) hF

/-! ### Vote types, certificates, and authenticated messages -/

/-- The three distinct vote (prepare) types in Pipelined Moonshot (`arXiv:2403.16637`, Section 3):
votes cannot be aggregated into a QC unless they share the same type. -/
inductive VoteKind where
  /-- Optimistic vote (`opt-vote` / `prepare_o`). -/
  | opt
  /-- Normal vote (`vote` / `prepare_n`). -/
  | normal
  /-- Fallback vote (`fb-vote` / `prepare_f`). -/
  | fallback
  deriving @[expose] DecidableEq

/-- A Quorum Certificate (QC) in Pipelined Moonshot: either the initial genesis certificate
`C_0(B_0)` or an aggregation of same-type votes from a quorum of validators for `(view, block)`. -/
inductive QuorumCert (P Payload : Type*) where
  /-- The initial genesis quorum certificate at view `0` for `Block.genesis`. -/
  | genesis : QuorumCert P Payload
  /-- A quorum certificate formed from votes of type `kind` by `voters` for `block` in `view`. -/
  | mk (kind : VoteKind) (view : ℕ) (block : Block Payload) (voters : Finset P) :
      QuorumCert P Payload
  deriving @[expose] DecidableEq

namespace QuorumCert

/-- The view number of a quorum certificate (`0` for `genesis`). -/
@[expose] def view {P Payload : Type*} : QuorumCert P Payload → ℕ
  | .genesis => 0
  | .mk _ v _ _ => v

/-- The block certified by a quorum certificate (`Block.genesis` for `genesis`). -/
@[expose] def block {P Payload : Type*} : QuorumCert P Payload → Block Payload
  | .genesis => .genesis
  | .mk _ _ b _ => b

@[simp]
theorem view_genesis {P Payload : Type*} :
    (QuorumCert.genesis : QuorumCert P Payload).view = 0 := rfl

@[simp]
theorem view_mk {P Payload : Type*} (k : VoteKind) (v : ℕ) (b : Block Payload) (vs : Finset P) :
    (QuorumCert.mk k v b vs).view = v := rfl

@[simp]
theorem block_genesis {P Payload : Type*} :
    (QuorumCert.genesis : QuorumCert P Payload).block = Block.genesis := rfl

@[simp]
theorem block_mk {P Payload : Type*} (k : VoteKind) (v : ℕ) (b : Block Payload) (vs : Finset P) :
    (QuorumCert.mk k v b vs).block = b := rfl

end QuorumCert

/-- A signed timeout message `<timeout, view, lock>_sender`
(`arXiv:2403.16637`, Figure 1 item 4). -/
@[ext]
structure TimeoutMsg (P Payload : Type*) where
  /-- View being timed out. -/
  view : ℕ
  /-- Sender's locked QC at the time the timeout message is sent. -/
  lock : QuorumCert P Payload
  /-- Validator signing this timeout message. -/
  sender : P
  deriving @[expose] DecidableEq

/-- A Timeout Certificate `TC_view` aggregating timeout messages for `view` from a quorum of
validators (`arXiv:2403.16637`, Section 3 & Section 4.2). -/
@[ext]
structure TimeoutCert (P Payload : Type*) where
  /-- View certified by this timeout certificate. -/
  view : ℕ
  /-- Constituent timeout messages. -/
  msgs : Finset (TimeoutMsg P Payload)
  deriving @[expose] DecidableEq

/-- `qc` is a highest-ranked quorum certificate embedded in `tc`: it appears as the lock of some
timeout message in `tc.msgs` and its view is at least that of every lock in `tc.msgs`. -/
@[expose] def HighestQC {P Payload : Type*} (tc : TimeoutCert P Payload)
    (qc : QuorumCert P Payload) : Prop :=
  (∃ tm ∈ tc.msgs, tm.lock = qc) ∧ ∀ tm ∈ tc.msgs, tm.lock.view ≤ qc.view

instance instDecidableHighestQC {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (tc : TimeoutCert P Payload) (qc : QuorumCert P Payload) : Decidable (HighestQC tc qc) :=
  inferInstanceAs (Decidable ((∃ tm ∈ tc.msgs, tm.lock = qc) ∧ _))

/-- Authenticated network messages of Pipelined Moonshot (`arXiv:2403.16637`, Section 3 Figure 1
and Section 4.2). -/
inductive MoonshotMsg (P Payload : Type*) where
  /-- Normal proposal `<propose, block, qc, view>` signed by `leader view`. -/
  | proposeNormal (view : ℕ) (block : Block Payload) (qc : QuorumCert P Payload)
  /-- Fallback proposal `<fb-propose, block, highQC, tc, view>` signed by `leader view`. -/
  | proposeFallback (view : ℕ) (block : Block Payload) (highQC : QuorumCert P Payload)
      (tc : TimeoutCert P Payload)
  /-- Optimistic proposal `<opt-propose, block, view>` signed by `leader view`. -/
  | proposeOpt (view : ℕ) (block : Block Payload)
  /-- Vote (prepare) message of type `kind` for `(block, view)` signed by `sender`. -/
  | vote (kind : VoteKind) (view : ℕ) (block : Block Payload) (sender : P)
  /-- Timeout message `<timeout, tm.view, tm.lock>_{tm.sender}` signed by `tm.sender`. -/
  | timeout (tm : TimeoutMsg P Payload)
  deriving @[expose] DecidableEq

/-- The authenticated signer of a `MoonshotMsg` under leader schedule `leader`
(`arXiv:2403.16637`, Section 4.1). -/
@[expose] def MoonshotMsg.signer {P Payload : Type*} (leader : ℕ → P) :
    MoonshotMsg P Payload → P
  | .proposeNormal v _ _ => leader v
  | .proposeFallback v _ _ _ => leader v
  | .proposeOpt v _ => leader v
  | .vote _ _ _ i => i
  | .timeout tm => tm.sender

/-! ### Certificate validity predicates (Section 4.2, Quorum verification) -/

/-- A quorum certificate `qc` is valid over network `net` under quorum system `qs` if it is
`genesis` or carries `0 < v`, `b.view = v`, a quorum `voters ∈ qs.quorums`, and matching
same-type votes from every `q ∈ voters` in `net`. -/
@[expose] def QuorumCert.ValidIn {P Payload : Type*}
    (qs : QuorumSystem P) (net : Finset (MoonshotMsg P Payload)) :
    QuorumCert P Payload → Prop
  | .genesis => True
  | .mk kind v b voters =>
    0 < v ∧ b.view = v ∧ voters ∈ qs.quorums ∧
      ∀ q ∈ voters, MoonshotMsg.vote kind v b q ∈ net

instance instDecidableQuorumCertValidIn {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (qs : QuorumSystem P) (net : Finset (MoonshotMsg P Payload)) (qc : QuorumCert P Payload) :
    Decidable (qc.ValidIn qs net) := by
  cases qc with
  | genesis => exact isTrue trivial
  | mk kind v b voters =>
    exact inferInstanceAs (Decidable (0 < v ∧ b.view = v ∧ voters ∈ qs.quorums ∧ _))

/-- A timeout message `tm` is valid over `net` when `0 < tm.view`, `tm` is present on `net`,
its embedded lock `tm.lock` is valid on `net`, and `tm.lock.view < tm.view`. -/
@[expose] def TimeoutMsg.ValidIn {P Payload : Type*}
    (qs : QuorumSystem P) (net : Finset (MoonshotMsg P Payload))
    (tm : TimeoutMsg P Payload) : Prop :=
  0 < tm.view ∧ MoonshotMsg.timeout tm ∈ net ∧ tm.lock.ValidIn qs net ∧ tm.lock.view < tm.view

instance instDecidableTimeoutMsgValidIn {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (qs : QuorumSystem P) (net : Finset (MoonshotMsg P Payload)) (tm : TimeoutMsg P Payload) :
    Decidable (tm.ValidIn qs net) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A timeout certificate `tc` is valid over `net` when `0 < tc.view`, the senders of `tc.msgs`
form a quorum in `qs`, and every constituent `tm ∈ tc.msgs` is a valid timeout for `tc.view`. -/
@[expose] def TimeoutCert.ValidIn {P Payload : Type*} [DecidableEq P]
    (qs : QuorumSystem P) (net : Finset (MoonshotMsg P Payload))
    (tc : TimeoutCert P Payload) : Prop :=
  0 < tc.view ∧
    (tc.msgs.image TimeoutMsg.sender) ∈ qs.quorums ∧
    ∀ tm ∈ tc.msgs, tm.view = tc.view ∧ tm.ValidIn qs net

instance instDecidableTimeoutCertValidIn {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (qs : QuorumSystem P) (net : Finset (MoonshotMsg P Payload)) (tc : TimeoutCert P Payload) :
    Decidable (tc.ValidIn qs net) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Every valid quorum certificate certifies a block whose view matches the certificate view. -/
theorem QuorumCert.ValidIn.block_view_eq {P Payload : Type*}
    {qs : QuorumSystem P} {net : Finset (MoonshotMsg P Payload)} {qc : QuorumCert P Payload}
    (hqc : qc.ValidIn qs net) : qc.block.view = qc.view := by
  cases qc with
  | genesis => rfl
  | mk kind v b voters => exact hqc.2.1

/-- `QuorumCert.ValidIn` is monotone with respect to network growth. -/
theorem QuorumCert.ValidIn.mono {P Payload : Type*}
    {qs : QuorumSystem P} {net₁ net₂ : Finset (MoonshotMsg P Payload)} (hsub : net₁ ⊆ net₂)
    {qc : QuorumCert P Payload} (hqc : qc.ValidIn qs net₁) : qc.ValidIn qs net₂ := by
  cases qc with
  | genesis => trivial
  | mk kind v b voters =>
    exact ⟨hqc.1, hqc.2.1, hqc.2.2.1, fun q hq => hsub (hqc.2.2.2 q hq)⟩

/-- `TimeoutMsg.ValidIn` is monotone with respect to network growth. -/
theorem TimeoutMsg.ValidIn.mono {P Payload : Type*}
    {qs : QuorumSystem P} {net₁ net₂ : Finset (MoonshotMsg P Payload)} (hsub : net₁ ⊆ net₂)
    {tm : TimeoutMsg P Payload} (htm : tm.ValidIn qs net₁) : tm.ValidIn qs net₂ :=
  ⟨htm.1, hsub htm.2.1, htm.2.2.1.mono hsub, htm.2.2.2⟩

/-- `TimeoutCert.ValidIn` is monotone with respect to network growth. -/
theorem TimeoutCert.ValidIn.mono {P Payload : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {net₁ net₂ : Finset (MoonshotMsg P Payload)} (hsub : net₁ ⊆ net₂)
    {tc : TimeoutCert P Payload} (htc : tc.ValidIn qs net₁) : tc.ValidIn qs net₂ :=
  ⟨htc.1, htc.2.1, fun tm htm => ⟨(htc.2.2 tm htm).1, (htc.2.2 tm htm).2.mono hsub⟩⟩

/-- Any highest QC in a valid timeout certificate is valid and has view `< tc.view`. -/
theorem HighestQC.valid_and_view_lt {P Payload : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {net : Finset (MoonshotMsg P Payload)} {tc : TimeoutCert P Payload}
    {qc : QuorumCert P Payload} (htc : tc.ValidIn qs net) (hhi : HighestQC tc qc) :
    qc.ValidIn qs net ∧ qc.view < tc.view := by
  obtain ⟨⟨tm, htm, rfl⟩, _⟩ := hhi
  obtain ⟨hv, hvalid⟩ := htc.2.2 tm htm
  exact ⟨hvalid.2.2.1, hv ▸ hvalid.2.2.2⟩

/-! ### Validator local state, global state, and protocol transitions -/

/-- Local state of an honest validator in Pipelined Moonshot (`arXiv:2403.16637`, Figure 1 and
Appendix A). -/
@[ext]
structure ValidatorState (P Payload : Type*) where
  /-- Current active view `r_c` (`1` initially). -/
  view : ℕ
  /-- Boolean timer-expiry abstraction `t_r` (Section 4.1; `false` initially). -/
  timerExpired : Bool
  /-- Highest-view observed QC `lock` (`QuorumCert.genesis` initially). -/
  lock : QuorumCert P Payload
  /-- Highest view for which a timeout message was sent `timeout_view` / `t_l` (`0` initially). -/
  timeoutView : ℕ
  /-- Set of views for which this validator has sent a timeout message. -/
  timedOutViews : Finset ℕ
  /-- Highest view in which an optimistic vote was sent `a_o` (`0` initially). -/
  optVoteView : ℕ
  /-- Block optimistically voted for in `optVoteView` (`b_o`; `Block.genesis` initially). -/
  optVoteBlock : Block Payload
  /-- Highest view in which a normal vote was sent `a_n` (`0` initially). -/
  normalVoteView : ℕ
  /-- Highest view in which a fallback vote was sent `a_f` (`0` initially). -/
  fallbackVoteView : ℕ
  /-- Blocks directly committed by this validator (`∅` initially). -/
  directCommitted : Finset (Block Payload)
  /-- All blocks committed (directly or indirectly) by this validator (`{genesis}` initially). -/
  committed : Finset (Block Payload)
  /-- Latest block committed to this validator's local blockchain (`genesis` initially). -/
  latestCommitted : Block Payload
  deriving @[expose] DecidableEq

/-- Global asynchronous configuration of Pipelined Moonshot: the monotone set of authenticated
messages transmitted on the network and the local state of each validator. -/
@[ext]
structure MoonshotState (P Payload : Type*) where
  /-- Set of messages transmitted on the asynchronous network (models arbitrary delay,
  duplication, dropping, and reordering). -/
  network : Finset (MoonshotMsg P Payload)
  /-- Local state of each validator (only entries for `i ∉ F` represent honest validators). -/
  validators : P → ValidatorState P Payload

/-- Initial global configuration: empty network, every validator in view `1` locked on
`QuorumCert.genesis` with `Block.genesis` committed. -/
@[expose] def initMoonshotState (P Payload : Type*) :
    MoonshotState P Payload where
  network := ∅
  validators _ :=
    { view := 1
      timerExpired := false
      lock := .genesis
      timeoutView := 0
      timedOutViews := ∅
      optVoteView := 0
      optVoteBlock := .genesis
      normalVoteView := 0
      fallbackVoteView := 0
      directCommitted := ∅
      committed := {.genesis}
      latestCommitted := .genesis }

@[simp]
theorem initMoonshotState_network (P Payload : Type*) :
    (initMoonshotState P Payload).network = ∅ := rfl

@[simp]
theorem initMoonshotState_validators_view {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).view = 1 := rfl

@[simp]
theorem initMoonshotState_validators_timerExpired {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).timerExpired = false := rfl

@[simp]
theorem initMoonshotState_validators_lock {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).lock = .genesis := rfl

@[simp]
theorem initMoonshotState_validators_timeoutView {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).timeoutView = 0 := rfl

@[simp]
theorem initMoonshotState_validators_timedOutViews {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).timedOutViews = ∅ := rfl

@[simp]
theorem initMoonshotState_validators_optVoteView {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).optVoteView = 0 := rfl

@[simp]
theorem initMoonshotState_validators_optVoteBlock {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).optVoteBlock = .genesis := rfl

@[simp]
theorem initMoonshotState_validators_normalVoteView {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).normalVoteView = 0 := rfl

@[simp]
theorem initMoonshotState_validators_fallbackVoteView {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).fallbackVoteView = 0 := rfl

@[simp]
theorem initMoonshotState_validators_directCommitted {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).directCommitted = ∅ := rfl

@[simp]
theorem initMoonshotState_validators_committed {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).committed = {.genesis} := rfl

@[simp]
theorem initMoonshotState_validators_latestCommitted {P Payload : Type*} (i : P) :
    ((initMoonshotState P Payload).validators i).latestCommitted = .genesis := rfl

/-- Process a valid QC (`Advance View` + `Lock` in Figure 1; `qc_processing` in Appendix A):
updates `lock` if `qc.view > r.lock.view`, and advances `view` to `qc.view + 1` (resetting
`timerExpired`) if `r.view < qc.view + 1`. -/
@[expose] def applyQC {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : ValidatorState P Payload :=
  let lock' := if r.lock.view < qc.view then qc else r.lock
  if r.view < qc.view + 1 then
    { r with view := qc.view + 1, timerExpired := false, lock := lock' }
  else
    { r with lock := lock' }

/-- `applyQC` never decreases the validator's view. -/
theorem applyQC_view_ge {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : r.view ≤ (applyQC r qc).view := by
  simp only [applyQC]
  split_ifs <;> dsimp only <;> omega

/-- `applyQC` ensures the validator's view is at least `qc.view + 1`. -/
theorem applyQC_view_ge_succ {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : qc.view + 1 ≤ (applyQC r qc).view := by
  simp only [applyQC]
  split_ifs <;> dsimp only <;> omega

/-- `applyQC` sets `view` to `max r.view (qc.view + 1)`. -/
@[simp]
theorem applyQC_view {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).view = max r.view (qc.view + 1) := by
  simp only [applyQC]
  split_ifs <;> dsimp only <;> omega

/-- `applyQC` never decreases the validator's lock view. -/
theorem applyQC_lock_view_ge {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : r.lock.view ≤ (applyQC r qc).lock.view := by
  simp only [applyQC]
  split_ifs <;> dsimp only <;> omega

/-- `applyQC` ensures the validator's lock view is at least `qc.view`. -/
theorem applyQC_lock_view_ge_qc {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : qc.view ≤ (applyQC r qc).lock.view := by
  simp only [applyQC]
  split_ifs <;> dsimp only <;> omega

/-- `applyQC` updates `lock` to `if r.lock.view < qc.view then qc else r.lock`. -/
@[simp]
theorem applyQC_lock {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) :
    (applyQC r qc).lock = if r.lock.view < qc.view then qc else r.lock := by
  simp only [applyQC]
  split_ifs <;> rfl

/-- `applyQC` resets `timerExpired` to `false` when advancing view, leaving it unchanged
otherwise. -/
@[simp]
theorem applyQC_timerExpired {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) :
    (applyQC r qc).timerExpired = if r.view < qc.view + 1 then false else r.timerExpired := by
  simp only [applyQC]
  split_ifs <;> rfl

/-- `applyQC` preserves the strict invariant `lock.view < view`. -/
theorem applyQC_lock_lt_view {P Payload : Type*} {r : ValidatorState P Payload}
    {qc : QuorumCert P Payload} (hlt : r.lock.view < r.view) :
    (applyQC r qc).lock.view < (applyQC r qc).view := by
  simp only [applyQC]
  split_ifs <;> dsimp only <;> omega

/-- `applyQC` preserves validity of the stored lock QC. -/
theorem applyQC_lock_valid {P Payload : Type*} {qs : QuorumSystem P}
    {net : Finset (MoonshotMsg P Payload)} {r : ValidatorState P Payload}
    {qc : QuorumCert P Payload} (hr : r.lock.ValidIn qs net) (hqc : qc.ValidIn qs net) :
    (applyQC r qc).lock.ValidIn qs net := by
  simp only [applyQC]
  split_ifs <;> dsimp only <;> assumption

/-- `applyQC` preserves `timeoutView`. -/
@[simp]
theorem applyQC_timeoutView {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).timeoutView = r.timeoutView := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` preserves `timedOutViews`. -/
@[simp]
theorem applyQC_timedOutViews {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).timedOutViews = r.timedOutViews := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` preserves `optVoteView`. -/
@[simp]
theorem applyQC_optVoteView {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).optVoteView = r.optVoteView := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` preserves `optVoteBlock`. -/
@[simp]
theorem applyQC_optVoteBlock {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).optVoteBlock = r.optVoteBlock := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` preserves `normalVoteView`. -/
@[simp]
theorem applyQC_normalVoteView {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).normalVoteView = r.normalVoteView := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` preserves `fallbackVoteView`. -/
@[simp]
theorem applyQC_fallbackVoteView {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).fallbackVoteView = r.fallbackVoteView := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` preserves `directCommitted`. -/
@[simp]
theorem applyQC_directCommitted {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).directCommitted = r.directCommitted := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` preserves `committed`. -/
@[simp]
theorem applyQC_committed {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).committed = r.committed := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` preserves `latestCommitted`. -/
@[simp]
theorem applyQC_latestCommitted {P Payload : Type*} (r : ValidatorState P Payload)
    (qc : QuorumCert P Payload) : (applyQC r qc).latestCommitted = r.latestCommitted := by
  simp only [applyQC]; split_ifs <;> rfl

/-- `applyQC` is a no-op when `qc.view ≤ r.lock.view` and `qc.view + 1 ≤ r.view`. -/
theorem applyQC_eq_self {P Payload : Type*} {r : ValidatorState P Payload}
    {qc : QuorumCert P Payload} (hlock : qc.view ≤ r.lock.view) (hview : qc.view + 1 ≤ r.view) :
    applyQC r qc = r := by
  simp only [applyQC, ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr hlock)),
    ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr hview))]

/-- Process a valid TC (`Advance View` in Figure 1; `tc_processing` in Appendix A): advances
`view` to `tc.view + 1` (resetting `timerExpired`) if `r.view < tc.view + 1`. -/
@[expose] def applyTC {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : ValidatorState P Payload :=
  if r.view < tc.view + 1 then
    { r with view := tc.view + 1, timerExpired := false }
  else r

/-- `applyTC` never decreases the validator's view. -/
theorem applyTC_view_ge {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : r.view ≤ (applyTC r tc).view := by
  simp only [applyTC]
  split_ifs
  · dsimp only; omega
  · exact le_rfl

/-- `applyTC` sets `view` to `max r.view (tc.view + 1)`. -/
@[simp]
theorem applyTC_view {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).view = max r.view (tc.view + 1) := by
  simp only [applyTC]
  split_ifs
  · dsimp only; omega
  · omega

/-- `applyTC` resets `timerExpired` to `false` when advancing view, leaving it unchanged
otherwise. -/
@[simp]
theorem applyTC_timerExpired {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) :
    (applyTC r tc).timerExpired = if r.view < tc.view + 1 then false else r.timerExpired := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `lock`. -/
@[simp]
theorem applyTC_lock {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).lock = r.lock := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `timeoutView`. -/
@[simp]
theorem applyTC_timeoutView {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).timeoutView = r.timeoutView := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `timedOutViews`. -/
@[simp]
theorem applyTC_timedOutViews {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).timedOutViews = r.timedOutViews := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `optVoteView`. -/
@[simp]
theorem applyTC_optVoteView {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).optVoteView = r.optVoteView := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `optVoteBlock`. -/
@[simp]
theorem applyTC_optVoteBlock {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).optVoteBlock = r.optVoteBlock := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `normalVoteView`. -/
@[simp]
theorem applyTC_normalVoteView {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).normalVoteView = r.normalVoteView := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `fallbackVoteView`. -/
@[simp]
theorem applyTC_fallbackVoteView {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).fallbackVoteView = r.fallbackVoteView := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `directCommitted`. -/
@[simp]
theorem applyTC_directCommitted {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).directCommitted = r.directCommitted := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `committed`. -/
@[simp]
theorem applyTC_committed {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).committed = r.committed := by
  simp only [applyTC]; split_ifs <;> rfl

/-- `applyTC` preserves `latestCommitted`. -/
@[simp]
theorem applyTC_latestCommitted {P Payload : Type*} (r : ValidatorState P Payload)
    (tc : TimeoutCert P Payload) : (applyTC r tc).latestCommitted = r.latestCommitted := by
  simp only [applyTC]; split_ifs <;> rfl

/-- Apply Direct Commit and Indirect Commit for block `b` (Figure 1 bottom items 2–3): inserts `b`
into `directCommitted`, commits `b` and all of `b.ancestors`, and updates `latestCommitted` when
`b.height > r.latestCommitted.height`. -/
@[expose] def applyDirectCommit {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) : ValidatorState P Payload :=
  let latest' := if r.latestCommitted.height < b.height then b else r.latestCommitted
  { r with
    directCommitted := insert b r.directCommitted
    committed := r.committed ∪ b.ancestors
    latestCommitted := latest' }

@[simp]
theorem applyDirectCommit_view {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).view = r.view := rfl

@[simp]
theorem applyDirectCommit_timerExpired {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).timerExpired = r.timerExpired := rfl

@[simp]
theorem applyDirectCommit_lock {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).lock = r.lock := rfl

@[simp]
theorem applyDirectCommit_timeoutView {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).timeoutView = r.timeoutView := rfl

@[simp]
theorem applyDirectCommit_timedOutViews {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).timedOutViews = r.timedOutViews := rfl

@[simp]
theorem applyDirectCommit_optVoteView {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).optVoteView = r.optVoteView := rfl

@[simp]
theorem applyDirectCommit_optVoteBlock {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).optVoteBlock = r.optVoteBlock := rfl

@[simp]
theorem applyDirectCommit_normalVoteView {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).normalVoteView = r.normalVoteView := rfl

@[simp]
theorem applyDirectCommit_fallbackVoteView {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).fallbackVoteView = r.fallbackVoteView := rfl

@[simp]
theorem applyDirectCommit_directCommitted {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).directCommitted = insert b r.directCommitted := rfl

@[simp]
theorem applyDirectCommit_committed {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).committed = r.committed ∪ b.ancestors := rfl

@[simp]
theorem applyDirectCommit_latestCommitted {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) :
    (applyDirectCommit r b).latestCommitted =
      if r.latestCommitted.height < b.height then b else r.latestCommitted := rfl

/-- Condition `send_prepare_n_condition` for casting a normal vote in Appendix A (lines 459–463)
and Figure 1 item 2(b)(i). -/
@[expose] def sendPrepareNCondition {P Payload : Type*}
    (r : ValidatorState P Payload) (b : Block Payload) (qc : QuorumCert P Payload) : Prop :=
  b.view = r.view ∧
    r.timerExpired = false ∧
    r.normalVoteView < r.view ∧
    r.fallbackVoteView < r.view ∧
    r.timeoutView < r.view ∧
    (r.optVoteView < r.view ∨ r.optVoteBlock = b) ∧
    DirectlyExtends b qc.block ∧
    qc.view + 1 = r.view

/-- Characterization of `sendPrepareNCondition`. -/
theorem sendPrepareNCondition_iff {P Payload : Type*}
    (r : ValidatorState P Payload) (b : Block Payload) (qc : QuorumCert P Payload) :
    sendPrepareNCondition r b qc ↔
      b.view = r.view ∧
      r.timerExpired = false ∧
      r.normalVoteView < r.view ∧
      r.fallbackVoteView < r.view ∧
      r.timeoutView < r.view ∧
      (r.optVoteView < r.view ∨ r.optVoteBlock = b) ∧
      DirectlyExtends b qc.block ∧
      qc.view + 1 = r.view := Iff.rfl

instance instDecidableSendPrepareNCondition {P Payload : Type*} [DecidableEq Payload]
    (r : ValidatorState P Payload) (b : Block Payload) (qc : QuorumCert P Payload) :
    Decidable (sendPrepareNCondition r b qc) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Optionally broadcast an optimistic proposal for view `v + 1` when validator `i` is
`leader (v + 1)` and has voted for `b` in view `v` (Figure 1 item 3; Appendix A lines 498–512). -/
@[expose] def addOptProposal {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (leader : ℕ → P) (i : P) (v : ℕ) (b : Block Payload) (optPayload : Option Payload)
    (net : Finset (MoonshotMsg P Payload)) : Finset (MoonshotMsg P Payload) :=
  match optPayload with
  | some pl =>
    if leader (v + 1) = i then
      insert (MoonshotMsg.proposeOpt (v + 1) (Block.mk (v + 1) b pl)) net
    else net
  | none => net

@[simp]
theorem addOptProposal_none {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (leader : ℕ → P) (i : P) (v : ℕ) (b : Block Payload)
    (net : Finset (MoonshotMsg P Payload)) :
    addOptProposal leader i v b none net = net := rfl

/-- When `leader (v + 1) = i`, `addOptProposal` with `some pl` inserts the optimistic proposal. -/
theorem addOptProposal_some_of_eq {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    {leader : ℕ → P} {i : P} {v : ℕ} (b : Block Payload) (pl : Payload)
    (net : Finset (MoonshotMsg P Payload)) (h : leader (v + 1) = i) :
    addOptProposal leader i v b (some pl) net =
      insert (MoonshotMsg.proposeOpt (v + 1) (Block.mk (v + 1) b pl)) net := by
  simp only [addOptProposal, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Adding an optional optimistic proposal never alters the set of vote messages on `net`. -/
@[simp]
theorem vote_mem_addOptProposal_iff {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    {leader : ℕ → P} {i : P} {v : ℕ} {b : Block Payload} {optPayload : Option Payload}
    {net : Finset (MoonshotMsg P Payload)} {k : VoteKind} {v' : ℕ} {b' : Block Payload} {p : P} :
    MoonshotMsg.vote k v' b' p ∈ addOptProposal leader i v b optPayload net ↔
      MoonshotMsg.vote k v' b' p ∈ net := by
  cases optPayload with
  | none => rfl
  | some pl =>
    simp only [addOptProposal]
    split_ifs <;> simp

/-- Adding an optional optimistic proposal never alters the set of timeout messages on `net`. -/
@[simp]
theorem timeout_mem_addOptProposal_iff {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    {leader : ℕ → P} {i : P} {v : ℕ} {b : Block Payload} {optPayload : Option Payload}
    {net : Finset (MoonshotMsg P Payload)} {tm : TimeoutMsg P Payload} :
    MoonshotMsg.timeout tm ∈ addOptProposal leader i v b optPayload net ↔
      MoonshotMsg.timeout tm ∈ net := by
  cases optPayload with
  | none => rfl
  | some pl =>
    simp only [addOptProposal]
    split_ifs <;> simp

/-- `addOptProposal` is inflationary on the network message set. -/
theorem subset_addOptProposal {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (leader : ℕ → P) (i : P) (v : ℕ) (b : Block Payload) (optPayload : Option Payload)
    (net : Finset (MoonshotMsg P Payload)) :
    net ⊆ addOptProposal leader i v b optPayload net := by
  cases optPayload with
  | none => exact Finset.Subset.refl _
  | some pl =>
    simp only [addOptProposal]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

/-- Atomic asynchronous protocol actions of Pipelined Moonshot (Figure 1 and Appendix A
Table 2). -/
inductive MoonshotAction (P Payload : Type*) where
  /-- Leader of view `v` broadcasts a normal proposal extending `qc.block` (Figure 1 item 1(a)). -/
  | proposeNormal (v : ℕ) (payload : Payload) (qc : QuorumCert P Payload)
  /-- Leader of view `v` broadcasts a fallback proposal extending `highQC.block`
  (Figure 1 item 1(b)). -/
  | proposeFallback (v : ℕ) (payload : Payload) (highQC : QuorumCert P Payload)
      (tc : TimeoutCert P Payload)
  /-- Validator `i` processes a valid QC (`qc_processing`, Table 2). -/
  | qcProcessing (i : P) (qc : QuorumCert P Payload)
  /-- Validator `i` processes an optimistic proposal and casts an optimistic vote
  (`optimistic_proposal_processing`, Table 2; Figure 1 items 2(a) & 3). -/
  | optProposalProcessing (i : P) (b : Block Payload) (optPayload : Option Payload)
  /-- Validator `i` processes a normal proposal and casts a normal vote
  (`normal_proposal_processing`, Table 2; Figure 1 items 2(b)(i) & 3; Appendix A). -/
  | normalProposalProcessing (i : P) (b : Block Payload) (qc : QuorumCert P Payload)
      (optPayload : Option Payload)
  /-- Validator `i` processes a fallback proposal and casts a fallback vote
  (`fallback_proposal_processing`, Table 2; Figure 1 items 2(b)(ii) & 3). -/
  | fallbackProposalProcessing (i : P) (b : Block Payload) (highQC : QuorumCert P Payload)
      (tc : TimeoutCert P Payload) (optPayload : Option Payload)
  /-- Validator `i`'s view timer expires (`timer_expire`, Table 2; Figure 1 item 4). -/
  | timerExpire (i : P)
  /-- Validator `i` observes `f + 1` distinct timeouts for view `v' ≥ view` and multicasts its
  timeout (`timeout_sync`, Table 2; Figure 1 item 4). -/
  | timeoutSync (i : P) (v' : ℕ) (tms : Finset (TimeoutMsg P Payload))
  /-- Validator `i` processes a valid timeout certificate (`tc_processing`, Table 2;
  Figure 1 items 4–5). -/
  | tcProcessing (i : P) (tc : TimeoutCert P Payload)
  /-- Validator `i` directly commits `qc₁.block` upon observing adjacent-view QCs `qc₁, qc₂`
  with `DirectlyExtends qc₂.block qc₁.block`, and indirectly commits all its ancestors
  (Figure 1 bottom items 2–3). -/
  | directCommit (i : P) (qc₁ qc₂ : QuorumCert P Payload)
  /-- A Byzantine validator (`m.signer leader ∈ F`) injects an arbitrary message `m` signed by
  itself or another Byzantine validator (Section 4.1). -/
  | byzSend (m : MoonshotMsg P Payload)
  deriving @[expose] DecidableEq

/-- Computable single-step transition function of Pipelined Moonshot under quorum system `qs`,
leader schedule `leader`, fault threshold `f`, and static Byzantine validator set `F`
(actions whose guards are not met stutter). -/
@[expose] def moonshotStep {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (qs : QuorumSystem P) (leader : ℕ → P) (f : ℕ) (F : Finset P)
    (st : MoonshotState P Payload) (act : MoonshotAction P Payload) :
    MoonshotState P Payload :=
  match act with
  | .proposeNormal v pl qc =>
    let i := leader v
    let r₁ := applyQC (st.validators i) qc
    if i ∉ F ∧ 0 < v ∧ qc.ValidIn qs st.network ∧ qc.view + 1 = v ∧ r₁.view = v then
      let b := Block.mk v qc.block pl
      { network := insert (MoonshotMsg.proposeNormal v b qc) st.network
        validators := Function.update st.validators i r₁ }
    else st
  | .proposeFallback v pl highQC tc =>
    let i := leader v
    let r₁ := applyQC (applyTC (st.validators i) tc) highQC
    if i ∉ F ∧ 0 < v ∧ tc.ValidIn qs st.network ∧ tc.view + 1 = v ∧
        HighestQC tc highQC ∧ r₁.view = v then
      let b := Block.mk v highQC.block pl
      { network := insert (MoonshotMsg.proposeFallback v b highQC tc) st.network
        validators := Function.update st.validators i r₁ }
    else st
  | .qcProcessing i qc =>
    if i ∉ F ∧ qc.ValidIn qs st.network then
      { st with validators := Function.update st.validators i (applyQC (st.validators i) qc) }
    else st
  | .optProposalProcessing i b optPayload =>
    let r := st.validators i
    if i ∉ F ∧ MoonshotMsg.proposeOpt r.view b ∈ st.network ∧
        b.view = r.view ∧
        r.timerExpired = false ∧
        r.timeoutView + 1 < r.view ∧
        r.lock.view + 1 = r.view ∧
        DirectlyExtends b r.lock.block ∧
        r.optVoteView < r.view ∧
        r.normalVoteView < r.view ∧
        r.fallbackVoteView < r.view then
      let net₁ := insert (MoonshotMsg.vote .opt r.view b i) st.network
      let net₂ := addOptProposal leader i r.view b optPayload net₁
      { network := net₂
        validators := Function.update st.validators i
          { r with optVoteView := r.view, optVoteBlock := b } }
    else st
  | .normalProposalProcessing i b qc optPayload =>
    let r₁ := applyQC (st.validators i) qc
    if i ∉ F ∧ qc.ValidIn qs st.network ∧
        MoonshotMsg.proposeNormal r₁.view b qc ∈ st.network ∧
        sendPrepareNCondition r₁ b qc then
      let net₁ := insert (MoonshotMsg.vote .normal r₁.view b i) st.network
      let net₂ := addOptProposal leader i r₁.view b optPayload net₁
      { network := net₂
        validators := Function.update st.validators i
          { r₁ with normalVoteView := r₁.view } }
    else st
  | .fallbackProposalProcessing i b highQC tc optPayload =>
    let r₁ := applyQC (applyTC (st.validators i) tc) highQC
    if i ∉ F ∧ tc.ValidIn qs st.network ∧ HighestQC tc highQC ∧
        MoonshotMsg.proposeFallback r₁.view b highQC tc ∈ st.network ∧
        b.view = r₁.view ∧
        r₁.timerExpired = false ∧
        r₁.normalVoteView < r₁.view ∧
        r₁.fallbackVoteView < r₁.view ∧
        r₁.timeoutView < r₁.view ∧
        DirectlyExtends b highQC.block ∧
        tc.view + 1 = r₁.view then
      let net₁ := insert (MoonshotMsg.vote .fallback r₁.view b i) st.network
      let net₂ := addOptProposal leader i r₁.view b optPayload net₁
      { network := net₂
        validators := Function.update st.validators i
          { r₁ with fallbackVoteView := r₁.view } }
    else st
  | .timerExpire i =>
    let r := st.validators i
    if i ∉ F then
      if r.view ∉ r.timedOutViews then
        let tm : TimeoutMsg P Payload := ⟨r.view, r.lock, i⟩
        { network := insert (MoonshotMsg.timeout tm) st.network
          validators := Function.update st.validators i
            { r with
              timerExpired := true
              timeoutView := max r.timeoutView r.view
              timedOutViews := insert r.view r.timedOutViews } }
      else
        { st with
          validators := Function.update st.validators i { r with timerExpired := true } }
    else st
  | .timeoutSync i v' tms =>
    let r := st.validators i
    if i ∉ F ∧ r.view ≤ v' ∧ v' ∉ r.timedOutViews ∧
        (∀ tm ∈ tms, tm.view = v' ∧ tm.ValidIn qs st.network) ∧
        f < (tms.image TimeoutMsg.sender).card then
      let tm : TimeoutMsg P Payload := ⟨v', r.lock, i⟩
      { network := insert (MoonshotMsg.timeout tm) st.network
        validators := Function.update st.validators i
          { r with
            timeoutView := max r.timeoutView v'
            timedOutViews := insert v' r.timedOutViews } }
    else st
  | .tcProcessing i tc =>
    let r := st.validators i
    if i ∉ F ∧ tc.ValidIn qs st.network then
      if r.view ≤ tc.view ∧ tc.view ∉ r.timedOutViews then
        let tm : TimeoutMsg P Payload := ⟨tc.view, r.lock, i⟩
        let r₁ :=
          { r with
            timeoutView := max r.timeoutView tc.view
            timedOutViews := insert tc.view r.timedOutViews }
        { network := insert (MoonshotMsg.timeout tm) st.network
          validators := Function.update st.validators i (applyTC r₁ tc) }
      else
        { st with validators := Function.update st.validators i (applyTC r tc) }
    else st
  | .directCommit i qc₁ qc₂ =>
    if i ∉ F ∧ qc₁.ValidIn qs st.network ∧ qc₂.ValidIn qs st.network ∧
        qc₁.view + 1 = qc₂.view ∧ DirectlyExtends qc₂.block qc₁.block then
      let r₁ := applyQC (applyQC (st.validators i) qc₁) qc₂
      { st with
        validators := Function.update st.validators i (applyDirectCommit r₁ qc₁.block) }
    else st
  | .byzSend m =>
    if m.signer leader ∈ F then
      { st with network := insert m st.network }
    else st

section StepEquations

variable {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
  (qs : QuorumSystem P) (leader : ℕ → P) (f : ℕ) (F : Finset P)
  (st : MoonshotState P Payload)

/-- Step equation for `MoonshotAction.proposeNormal`. -/
theorem moonshotStep_proposeNormal (v : ℕ) (pl : Payload) (qc : QuorumCert P Payload) :
    moonshotStep qs leader f F st (.proposeNormal v pl qc) =
      let i := leader v
      let r₁ := applyQC (st.validators i) qc
      if i ∉ F ∧ 0 < v ∧ qc.ValidIn qs st.network ∧ qc.view + 1 = v ∧ r₁.view = v then
        { network := insert (MoonshotMsg.proposeNormal v (Block.mk v qc.block pl) qc) st.network
          validators := Function.update st.validators i r₁ }
      else st := rfl

/-- Step equation for `MoonshotAction.proposeFallback`. -/
theorem moonshotStep_proposeFallback (v : ℕ) (pl : Payload)
    (highQC : QuorumCert P Payload) (tc : TimeoutCert P Payload) :
    moonshotStep qs leader f F st (.proposeFallback v pl highQC tc) =
      let i := leader v
      let r₁ := applyQC (applyTC (st.validators i) tc) highQC
      if i ∉ F ∧ 0 < v ∧ tc.ValidIn qs st.network ∧ tc.view + 1 = v ∧
          HighestQC tc highQC ∧ r₁.view = v then
        { network :=
            insert (MoonshotMsg.proposeFallback v (Block.mk v highQC.block pl) highQC tc)
              st.network
          validators := Function.update st.validators i r₁ }
      else st := rfl

/-- Step equation for `MoonshotAction.qcProcessing`. -/
theorem moonshotStep_qcProcessing (i : P) (qc : QuorumCert P Payload) :
    moonshotStep qs leader f F st (.qcProcessing i qc) =
      if i ∉ F ∧ qc.ValidIn qs st.network then
        { st with validators := Function.update st.validators i (applyQC (st.validators i) qc) }
      else st := rfl

/-- Step equation for `MoonshotAction.optProposalProcessing`. -/
theorem moonshotStep_optProposalProcessing (i : P) (b : Block Payload)
    (optPayload : Option Payload) :
    moonshotStep qs leader f F st (.optProposalProcessing i b optPayload) =
      let r := st.validators i
      if i ∉ F ∧ MoonshotMsg.proposeOpt r.view b ∈ st.network ∧
          b.view = r.view ∧ r.timerExpired = false ∧
          r.timeoutView + 1 < r.view ∧ r.lock.view + 1 = r.view ∧
          DirectlyExtends b r.lock.block ∧ r.optVoteView < r.view ∧
          r.normalVoteView < r.view ∧ r.fallbackVoteView < r.view then
        { network := addOptProposal leader i r.view b optPayload
            (insert (MoonshotMsg.vote .opt r.view b i) st.network)
          validators := Function.update st.validators i
            { r with optVoteView := r.view, optVoteBlock := b } }
      else st := rfl

/-- Step equation for `MoonshotAction.normalProposalProcessing`. -/
theorem moonshotStep_normalProposalProcessing (i : P) (b : Block Payload)
    (qc : QuorumCert P Payload) (optPayload : Option Payload) :
    moonshotStep qs leader f F st (.normalProposalProcessing i b qc optPayload) =
      let r₁ := applyQC (st.validators i) qc
      if i ∉ F ∧ qc.ValidIn qs st.network ∧
          MoonshotMsg.proposeNormal r₁.view b qc ∈ st.network ∧
          sendPrepareNCondition r₁ b qc then
        { network := addOptProposal leader i r₁.view b optPayload
            (insert (MoonshotMsg.vote .normal r₁.view b i) st.network)
          validators := Function.update st.validators i { r₁ with normalVoteView := r₁.view } }
      else st := rfl

/-- Step equation for `MoonshotAction.fallbackProposalProcessing`. -/
theorem moonshotStep_fallbackProposalProcessing (i : P) (b : Block Payload)
    (highQC : QuorumCert P Payload) (tc : TimeoutCert P Payload)
    (optPayload : Option Payload) :
    moonshotStep qs leader f F st (.fallbackProposalProcessing i b highQC tc optPayload) =
      let r₁ := applyQC (applyTC (st.validators i) tc) highQC
      if i ∉ F ∧ tc.ValidIn qs st.network ∧ HighestQC tc highQC ∧
          MoonshotMsg.proposeFallback r₁.view b highQC tc ∈ st.network ∧
          b.view = r₁.view ∧ r₁.timerExpired = false ∧
          r₁.normalVoteView < r₁.view ∧ r₁.fallbackVoteView < r₁.view ∧
          r₁.timeoutView < r₁.view ∧ DirectlyExtends b highQC.block ∧
          tc.view + 1 = r₁.view then
        { network := addOptProposal leader i r₁.view b optPayload
            (insert (MoonshotMsg.vote .fallback r₁.view b i) st.network)
          validators := Function.update st.validators i { r₁ with fallbackVoteView := r₁.view } }
      else st := rfl

/-- Step equation for `MoonshotAction.timerExpire`. -/
theorem moonshotStep_timerExpire (i : P) :
    moonshotStep qs leader f F st (.timerExpire i) =
      let r := st.validators i
      if i ∉ F then
        if r.view ∉ r.timedOutViews then
          { network := insert (MoonshotMsg.timeout ⟨r.view, r.lock, i⟩) st.network
            validators := Function.update st.validators i
              { r with
                timerExpired := true
                timeoutView := max r.timeoutView r.view
                timedOutViews := insert r.view r.timedOutViews } }
        else
          { st with
            validators := Function.update st.validators i { r with timerExpired := true } }
      else st := rfl

/-- Step equation for `MoonshotAction.timeoutSync`. -/
theorem moonshotStep_timeoutSync (i : P) (v' : ℕ) (tms : Finset (TimeoutMsg P Payload)) :
    moonshotStep qs leader f F st (.timeoutSync i v' tms) =
      let r := st.validators i
      if i ∉ F ∧ r.view ≤ v' ∧ v' ∉ r.timedOutViews ∧
          (∀ tm ∈ tms, tm.view = v' ∧ tm.ValidIn qs st.network) ∧
          f < (tms.image TimeoutMsg.sender).card then
        { network := insert (MoonshotMsg.timeout ⟨v', r.lock, i⟩) st.network
          validators := Function.update st.validators i
            { r with
              timeoutView := max r.timeoutView v'
              timedOutViews := insert v' r.timedOutViews } }
      else st := rfl

/-- Step equation for `MoonshotAction.tcProcessing`. -/
theorem moonshotStep_tcProcessing (i : P) (tc : TimeoutCert P Payload) :
    moonshotStep qs leader f F st (.tcProcessing i tc) =
      let r := st.validators i
      if i ∉ F ∧ tc.ValidIn qs st.network then
        if r.view ≤ tc.view ∧ tc.view ∉ r.timedOutViews then
          let r₁ :=
            { r with
              timeoutView := max r.timeoutView tc.view
              timedOutViews := insert tc.view r.timedOutViews }
          { network := insert (MoonshotMsg.timeout ⟨tc.view, r.lock, i⟩) st.network
            validators := Function.update st.validators i (applyTC r₁ tc) }
        else
          { st with validators := Function.update st.validators i (applyTC r tc) }
      else st := rfl

/-- Step equation for `MoonshotAction.directCommit`. -/
theorem moonshotStep_directCommit (i : P) (qc₁ qc₂ : QuorumCert P Payload) :
    moonshotStep qs leader f F st (.directCommit i qc₁ qc₂) =
      if i ∉ F ∧ qc₁.ValidIn qs st.network ∧ qc₂.ValidIn qs st.network ∧
          qc₁.view + 1 = qc₂.view ∧ DirectlyExtends qc₂.block qc₁.block then
        let r₁ := applyQC (applyQC (st.validators i) qc₁) qc₂
        { st with
          validators := Function.update st.validators i (applyDirectCommit r₁ qc₁.block) }
      else st := rfl

/-- Step equation for `MoonshotAction.byzSend`. -/
theorem moonshotStep_byzSend (m : MoonshotMsg P Payload) :
    moonshotStep qs leader f F st (.byzSend m) =
      if m.signer leader ∈ F then
        { st with network := insert m st.network }
      else st := rfl

end StepEquations

/-- Inductive reachability of global Pipelined Moonshot configurations from
`initMoonshotState P Payload`. -/
inductive MoonshotReachable {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    (qs : QuorumSystem P) (leader : ℕ → P) (f : ℕ) (F : Finset P) :
    MoonshotState P Payload → Prop where
  /-- The initial configuration is reachable. -/
  | init : MoonshotReachable qs leader f F (initMoonshotState P Payload)
  /-- Executing any `MoonshotAction` from a reachable configuration yields a reachable state. -/
  | step {st : MoonshotState P Payload} (act : MoonshotAction P Payload) :
      MoonshotReachable qs leader f F st →
      MoonshotReachable qs leader f F (moonshotStep qs leader f F st act)

/-- Folding a finite list of `MoonshotAction`s preserves `MoonshotReachable`. -/
theorem MoonshotReachable.foldl_steps {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
    {qs : QuorumSystem P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    (acts : List (MoonshotAction P Payload)) :
    MoonshotReachable qs leader f F (acts.foldl (moonshotStep qs leader f F) st) := by
  induction acts generalizing st with
  | nil => exact hst
  | cons a as ih => exact ih (MoonshotReachable.step a hst)

/-! ### Local blockchain, IVy `blockchain_prefix`, and SMR execution -/

/-- The committed local blockchain `B_i` of validator `i` in state `st`, represented as the
ordered list of blocks from `Block.genesis` to `(st.validators i).latestCommitted`
(`arXiv:2403.16637`, Section 3 *Safety*). -/
@[expose] def localBlockchain {P Payload : Type*}
    (st : MoonshotState P Payload) (i : P) : List (Block Payload) :=
  (st.validators i).latestCommitted.chain

/-- Characterization of `localBlockchain` as the chain of `latestCommitted`. -/
theorem localBlockchain_eq {P Payload : Type*} (st : MoonshotState P Payload) (i : P) :
    localBlockchain st i = (st.validators i).latestCommitted.chain := rfl

/-- The `blockchain_prefix(N1, N2)` relation from IVy's `full_safety` isolate
(`arXiv:2403.16637`, Section 4.2, lines 305–309):
1. the latest block committed by `i` is an ancestor of (or equal to) the latest block committed
   by `j`,
2. all blocks committed by `i` are also committed by `j`, and
3. every block committed by `j` but not by `i` is a descendant of the latest block committed by
   `i`. -/
@[expose] def BlockchainPrefix {P Payload : Type*}
    (st : MoonshotState P Payload) (i j : P) : Prop :=
  IsAncestor (st.validators i).latestCommitted (st.validators j).latestCommitted ∧
    (st.validators i).committed ⊆ (st.validators j).committed ∧
    ∀ b ∈ (st.validators j).committed, b ∉ (st.validators i).committed →
      IsAncestor (st.validators i).latestCommitted b

/-- Deterministic state-machine replication (SMR) execution of a blockchain of blocks starting from
`smInit` with transition function `smStep` (`Block.genesis` leaves the state unchanged; each
non-genesis block applies its `payload`). -/
@[expose] def executeBlockchain {S Payload : Type*} (smInit : S) (smStep : S → Payload → S) :
    List (Block Payload) → S
  | [] => smInit
  | b :: bs =>
    let st' :=
      match b with
      | .genesis => smInit
      | .mk _ _ pl => smStep smInit pl
    executeBlockchain st' smStep bs

/-- Executing a concatenated blockchain equals executing the suffix from the state reached after
the prefix. -/
theorem executeBlockchain_append {S Payload : Type*} (smInit : S) (smStep : S → Payload → S)
    (l₁ l₂ : List (Block Payload)) :
    executeBlockchain smInit smStep (l₁ ++ l₂) =
      executeBlockchain (executeBlockchain smInit smStep l₁) smStep l₂ := by
  induction l₁ generalizing smInit with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, executeBlockchain]
    exact ih _

end Papers.arxiv_2403_16637
