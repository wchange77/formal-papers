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

public import Papers.arxiv_2403_16637.Safety

/-!
# Non-Vacuity Multi-Path Execution Witness and Byzantine Threshold Sharpness

This module provides two complementary concrete executions verifying that our formalization of
Pipelined Moonshot (`arXiv:2403.16637`) is both non-vacuous across all protocol paths and sharp
at the Byzantine threshold `3 * f < |P|`:

1. **Multi-path non-vacuity witness (`exists_multipath_execution_fin4`)**: on `Fin 4` with
   `f = 1`, `F = {3}` (`|P| = 4 = 3 * f + 1`), and quorum threshold `2 * f + 1 = 3`, a concrete
   reachable execution exercises normal proposals/votes, optimistic proposals triggered upon
   voting, optimistic votes/QCs, view-timer expiry, `(f + 1)` timeout synchronization, timeout
   certificates, fallback proposals/votes/QCs, direct commit, and indirect commit, producing
   strict prefix chains `[genesis, B₁] <+: [genesis, B₁, B₂, B₄]` at honest validators `0` and
   `1`.
2. **Threshold sharpness fork counterexample (`exists_moonshot_fork_fin3`)**: on `Fin 3` with
   `f = 1`, `F = {2}` (`|P| = 3 = 3 * f`, violating `3 * f < |P|`), and quorum threshold `2`, a
   concrete reachable execution produces a genuine safety violation (fork) in which honest
   validators `0` and `1` commit divergent chains `[genesis, B_false]` and `[genesis, B_true]`.

## Main results

* `Papers.arxiv_2403_16637.exists_multipath_execution_fin4`: joint non-vacuity witness
  exercising normal, optimistic, timeout, fallback, and direct/indirect commit paths on `Fin 4`.
* `Papers.arxiv_2403_16637.exists_moonshot_fork_fin3`: sharpness counterexample demonstrating a
  reachable fork when `|P| = 3 * f`.
-/

public section

namespace Papers.arxiv_2403_16637

open Cslib.Distributed.ByzantineQuorum

/-! ### Linear-size symbolic stepping lemmas -/

section TraceHelpers

variable {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
  {qs : QuorumSystem P} {leader : ℕ → P} {f : ℕ} {F : Finset P}

private lemma step_proposeNormal {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {v : ℕ} (pl : Payload)
    {qc : QuorumCert P Payload}
    (hg : leader v ∉ F ∧ 0 < v ∧ qc.ValidIn qs st.network ∧ qc.view + 1 = v ∧
      (applyQC (st.validators (leader v)) qc).view = v) :
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      MoonshotMsg.proposeNormal v (Block.mk v qc.block pl) qc ∈ st'.network ∧
      st'.validators (leader v) = applyQC (st.validators (leader v)) qc ∧
      ∀ j, j ≠ leader v → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.proposeNormal v pl qc), .step _ hst, ?_⟩
  rw [moonshotStep_proposeNormal]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
  exact ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _, Function.update_self ..,
    fun j hj => Function.update_of_ne hj ..⟩

private lemma step_proposeFallback {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {v : ℕ} (pl : Payload)
    {highQC : QuorumCert P Payload} {tc : TimeoutCert P Payload}
    (hg : leader v ∉ F ∧ 0 < v ∧ tc.ValidIn qs st.network ∧ tc.view + 1 = v ∧
      HighestQC tc highQC ∧
      (applyQC (applyTC (st.validators (leader v)) tc) highQC).view = v) :
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      MoonshotMsg.proposeFallback v (Block.mk v highQC.block pl) highQC tc ∈ st'.network ∧
      st'.validators (leader v) = applyQC (applyTC (st.validators (leader v)) tc) highQC ∧
      ∀ j, j ≠ leader v → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.proposeFallback v pl highQC tc), .step _ hst, ?_⟩
  rw [moonshotStep_proposeFallback]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
  exact ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _, Function.update_self ..,
    fun j hj => Function.update_of_ne hj ..⟩

private lemma step_qcProcessing {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {i : P} {qc : QuorumCert P Payload}
    (hg : i ∉ F ∧ qc.ValidIn qs st.network) :
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      st'.validators i = applyQC (st.validators i) qc ∧
      ∀ j, j ≠ i → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.qcProcessing i qc), .step _ hst, ?_⟩
  rw [moonshotStep_qcProcessing, ite_eq_left_of_eq_true _ _ (eq_true hg)]
  exact ⟨Finset.Subset.refl _, Function.update_self .., fun j hj => Function.update_of_ne hj ..⟩

private lemma step_optVote {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {i : P} {b : Block Payload}
    (hg : let r := st.validators i
      i ∉ F ∧ MoonshotMsg.proposeOpt r.view b ∈ st.network ∧
        b.view = r.view ∧ r.timerExpired = false ∧
        r.timeoutView + 1 < r.view ∧ r.lock.view + 1 = r.view ∧
        DirectlyExtends b r.lock.block ∧
        r.optVoteView < r.view ∧ r.normalVoteView < r.view ∧ r.fallbackVoteView < r.view) :
    let r := st.validators i
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      MoonshotMsg.vote .opt r.view b i ∈ st'.network ∧
      st'.validators i = { r with optVoteView := r.view, optVoteBlock := b } ∧
      ∀ j, j ≠ i → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.optProposalProcessing i b none), .step _ hst, ?_⟩
  rw [moonshotStep_optProposalProcessing]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg), addOptProposal_none]
  exact ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _, Function.update_self ..,
    fun j hj => Function.update_of_ne hj ..⟩

private lemma step_normalVote {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {i : P} {b : Block Payload}
    {qc : QuorumCert P Payload}
    (hg : let r₁ := applyQC (st.validators i) qc
      i ∉ F ∧ qc.ValidIn qs st.network ∧
        MoonshotMsg.proposeNormal r₁.view b qc ∈ st.network ∧
        sendPrepareNCondition r₁ b qc) :
    let r₁ := applyQC (st.validators i) qc
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      MoonshotMsg.vote .normal r₁.view b i ∈ st'.network ∧
      st'.validators i = { r₁ with normalVoteView := r₁.view } ∧
      ∀ j, j ≠ i → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.normalProposalProcessing i b qc none), .step _ hst, ?_⟩
  rw [moonshotStep_normalProposalProcessing]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg), addOptProposal_none]
  exact ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _, Function.update_self ..,
    fun j hj => Function.update_of_ne hj ..⟩

private lemma step_normalVote_optPropose {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {i : P} {b : Block Payload}
    {qc : QuorumCert P Payload} (pl : Payload)
    (hldr : leader ((applyQC (st.validators i) qc).view + 1) = i)
    (hg : let r₁ := applyQC (st.validators i) qc
      i ∉ F ∧ qc.ValidIn qs st.network ∧
        MoonshotMsg.proposeNormal r₁.view b qc ∈ st.network ∧
        sendPrepareNCondition r₁ b qc) :
    let r₁ := applyQC (st.validators i) qc
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      MoonshotMsg.vote .normal r₁.view b i ∈ st'.network ∧
      MoonshotMsg.proposeOpt (r₁.view + 1) (Block.mk (r₁.view + 1) b pl) ∈ st'.network ∧
      st'.validators i = { r₁ with normalVoteView := r₁.view } ∧
      ∀ j, j ≠ i → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.normalProposalProcessing i b qc (some pl)),
    .step _ hst, ?_⟩
  rw [moonshotStep_normalProposalProcessing]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg), addOptProposal_some_of_eq _ _ _ hldr]
  refine ⟨(Finset.subset_insert _ _).trans (Finset.subset_insert _ _),
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _,
    Function.update_self .., fun j hj => Function.update_of_ne hj ..⟩

private lemma step_fallbackVote {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {i : P} {b : Block Payload}
    {highQC : QuorumCert P Payload} {tc : TimeoutCert P Payload}
    (hg : let r₁ := applyQC (applyTC (st.validators i) tc) highQC
      i ∉ F ∧ tc.ValidIn qs st.network ∧ HighestQC tc highQC ∧
        MoonshotMsg.proposeFallback r₁.view b highQC tc ∈ st.network ∧
        b.view = r₁.view ∧ r₁.timerExpired = false ∧
        r₁.normalVoteView < r₁.view ∧ r₁.fallbackVoteView < r₁.view ∧
        r₁.timeoutView < r₁.view ∧ DirectlyExtends b highQC.block ∧
        tc.view + 1 = r₁.view) :
    let r₁ := applyQC (applyTC (st.validators i) tc) highQC
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      MoonshotMsg.vote .fallback r₁.view b i ∈ st'.network ∧
      st'.validators i = { r₁ with fallbackVoteView := r₁.view } ∧
      ∀ j, j ≠ i → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.fallbackProposalProcessing i b highQC tc none),
    .step _ hst, ?_⟩
  rw [moonshotStep_fallbackProposalProcessing]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg), addOptProposal_none]
  exact ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _, Function.update_self ..,
    fun j hj => Function.update_of_ne hj ..⟩

private lemma step_timerExpire_fresh {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {i : P}
    (hi : i ∉ F) (hfresh : (st.validators i).view ∉ (st.validators i).timedOutViews) :
    let r := st.validators i
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      MoonshotMsg.timeout ⟨r.view, r.lock, i⟩ ∈ st'.network ∧
      st'.validators i =
        { r with
          timerExpired := true
          timeoutView := max r.timeoutView r.view
          timedOutViews := insert r.view r.timedOutViews } ∧
      ∀ j, j ≠ i → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.timerExpire i), .step _ hst, ?_⟩
  rw [moonshotStep_timerExpire]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hfresh)]
  exact ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _, Function.update_self ..,
    fun j hj => Function.update_of_ne hj ..⟩

private lemma step_timeoutSync {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {i : P} {v' : ℕ}
    {tms : Finset (TimeoutMsg P Payload)}
    (hg : let r := st.validators i
      i ∉ F ∧ r.view ≤ v' ∧ v' ∉ r.timedOutViews ∧
        (∀ tm ∈ tms, tm.view = v' ∧ tm.ValidIn qs st.network) ∧
        f < (tms.image TimeoutMsg.sender).card) :
    let r := st.validators i
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      MoonshotMsg.timeout ⟨v', r.lock, i⟩ ∈ st'.network ∧
      st'.validators i =
        { r with
          timeoutView := max r.timeoutView v'
          timedOutViews := insert v' r.timedOutViews } ∧
      ∀ j, j ≠ i → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.timeoutSync i v' tms), .step _ hst, ?_⟩
  rw [moonshotStep_timeoutSync]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
  exact ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _, Function.update_self ..,
    fun j hj => Function.update_of_ne hj ..⟩

private lemma step_directCommit {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {i : P} {qc₁ qc₂ : QuorumCert P Payload}
    (hg : i ∉ F ∧ qc₁.ValidIn qs st.network ∧ qc₂.ValidIn qs st.network ∧
      qc₁.view + 1 = qc₂.view ∧ DirectlyExtends qc₂.block qc₁.block) :
    let r₁ := applyQC (applyQC (st.validators i) qc₁) qc₂
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      st'.validators i = applyDirectCommit r₁ qc₁.block ∧
      ∀ j, j ≠ i → st'.validators j = st.validators j := by
  refine ⟨moonshotStep qs leader f F st (.directCommit i qc₁ qc₂), .step _ hst, ?_⟩
  rw [moonshotStep_directCommit]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
  exact ⟨Finset.Subset.refl _, Function.update_self .., fun j hj => Function.update_of_ne hj ..⟩

private lemma step_byzSend {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) {m : MoonshotMsg P Payload}
    (hm : m.signer leader ∈ F) :
    ∃ st' : MoonshotState P Payload,
      MoonshotReachable qs leader f F st' ∧
      st.network ⊆ st'.network ∧
      m ∈ st'.network ∧
      st'.validators = st.validators := by
  refine ⟨moonshotStep qs leader f F st (.byzSend m), .step _ hst, ?_⟩
  rw [moonshotStep_byzSend, ite_eq_left_of_eq_true _ _ (eq_true hm)]
  exact ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _, rfl⟩

end TraceHelpers

/-! ### Positive multi-path non-vacuity witness on `Fin 4` (`n = 3f + 1 = 4`, `f = 1`) -/

private def fin4Leader (v : ℕ) : Fin 4 :=
  ⟨v % 4, Nat.mod_lt v (by decide)⟩

private def fin4Honest : Finset (Fin 4) := {0, 1, 2}

private def b1Fin4 : Block ℕ := Block.mk 1 Block.genesis 10

private def b2Fin4 : Block ℕ := Block.mk 2 b1Fin4 20

private def b4Fin4 : Block ℕ := Block.mk 4 b2Fin4 40

private def b5Fin4 : Block ℕ := Block.mk 5 b4Fin4 50

private def qc1Fin4 : QuorumCert (Fin 4) ℕ := QuorumCert.mk .normal 1 b1Fin4 fin4Honest

private def qc2Fin4 : QuorumCert (Fin 4) ℕ := QuorumCert.mk .opt 2 b2Fin4 fin4Honest

private def tm0Fin4 : TimeoutMsg (Fin 4) ℕ := ⟨3, qc2Fin4, 0⟩

private def tm1Fin4 : TimeoutMsg (Fin 4) ℕ := ⟨3, qc2Fin4, 1⟩

private def tm2Fin4 : TimeoutMsg (Fin 4) ℕ := ⟨3, qc2Fin4, 2⟩

private def tc3Fin4 : TimeoutCert (Fin 4) ℕ := ⟨3, {tm0Fin4, tm1Fin4, tm2Fin4}⟩

private def qc4Fin4 : QuorumCert (Fin 4) ℕ := QuorumCert.mk .fallback 4 b4Fin4 fin4Honest

private def qc5Fin4 : QuorumCert (Fin 4) ℕ := QuorumCert.mk .normal 5 b5Fin4 fin4Honest

/-- Joint non-vacuity witness on `Fin 4` (`n = 3 * 1 + 1`, `f = 1`, `F = {3}`, quorum size
`2 * 1 + 1 = 3`): there exists a reachable Pipelined Moonshot configuration satisfying all
hypotheses of `pipelinedMoonshot_safety_three_f_plus_one` in which normal (`qc₁`, `qc₅`),
optimistic (`qc₂`), timeout (`tc₃`), and fallback (`qc₄`) certificates all form, honest validator
`0` has committed `[genesis, b₁]`, and honest validator `1` has committed the strictly longer
chain `[genesis, b₁, b₂, b₄]` (via direct commit of `b₄` and indirect commit of `b₂, b₁`). -/
theorem exists_multipath_execution_fin4 :
    let qs := thresholdQuorums (Fin 4) 3
    let F : Finset (Fin 4) := {3}
    Fintype.card (Fin 4) = 3 * 1 + 1 ∧ F.card ≤ 1 ∧ (0 : Fin 4) ∉ F ∧ (1 : Fin 4) ∉ F ∧
      HasQuorumIntersection qs F ∧
      ∃ (leader : ℕ → Fin 4) (st : MoonshotState (Fin 4) ℕ)
        (b₁ b₂ b₄ : Block ℕ)
        (qc₁ qc₂ qc₄ qc₅ : QuorumCert (Fin 4) ℕ) (tc₃ : TimeoutCert (Fin 4) ℕ),
        MoonshotReachable qs leader 1 F st ∧
        qc₁.ValidIn qs st.network ∧ qc₁.view = 1 ∧ qc₁.block = b₁ ∧
        qc₂.ValidIn qs st.network ∧ qc₂.view = 2 ∧ qc₂.block = b₂ ∧
        tc₃.ValidIn qs st.network ∧ tc₃.view = 3 ∧
        qc₄.ValidIn qs st.network ∧ qc₄.view = 4 ∧ qc₄.block = b₄ ∧
        qc₅.ValidIn qs st.network ∧ qc₅.view = 5 ∧
        localBlockchain st 0 = [Block.genesis, b₁] ∧
        localBlockchain st 1 = [Block.genesis, b₁, b₂, b₄] ∧
        BlockchainPrefix st 0 1 := by
  intro qs F
  have hqi : HasQuorumIntersection qs F :=
    hasQuorumIntersection_three_f_plus_one (P := Fin 4) (f := 1) (by decide) (by decide)
  have h0F : (0 : Fin 4) ∉ F := by decide
  have h1F : (1 : Fin 4) ∉ F := by decide
  have h2F : (2 : Fin 4) ∉ F := by decide
  have hQmem : fin4Honest ∈ qs.quorums := mem_thresholdQuorums_iff.mpr (by decide)
  -- Initial state and View 1: normal proposal by leader 1 and normal votes by {0, 1, 2}.
  let s0 := initMoonshotState (Fin 4) ℕ
  have h0 : MoonshotReachable qs fin4Leader 1 F s0 := .init
  have happGen : ∀ i : Fin 4, applyQC (s0.validators i) .genesis = s0.validators i :=
    fun i => applyQC_eq_self (by simp [s0]) (by simp [s0])
  obtain ⟨s1, hr1, _, hp1, hs1_1, hs1_o⟩ := step_proposeNormal h0 10 (v := 1) (qc := .genesis)
    ⟨by decide, by decide, trivial, rfl, by simp [s0]⟩
  have hv1_0 : s1.validators 0 = s0.validators 0 := hs1_o 0 (by decide)
  have hv1_1 : s1.validators 1 = s0.validators 1 := by
    simpa [fin4Leader, happGen] using hs1_1
  have hv1_2 : s1.validators 2 = s0.validators 2 := hs1_o 2 (by decide)
  obtain ⟨s2, hr2, hsub12, hvn1_0, hs2_0, hs2_o⟩ :=
    step_normalVote hr1 (i := 0) (b := b1Fin4) (qc := .genesis)
      ⟨h0F, trivial, by simpa [hv1_0, s0, b1Fin4] using hp1,
        (sendPrepareNCondition_iff ..).mpr (by simp [hv1_0, s0, b1Fin4])⟩
  have hv2_1 : s2.validators 1 = s0.validators 1 := (hs2_o 1 (by decide)).trans hv1_1
  have hv2_2 : s2.validators 2 = s0.validators 2 := (hs2_o 2 (by decide)).trans hv1_2
  obtain ⟨s3, hr3, hsub23, hvn1_1, hs3_1, hs3_o⟩ :=
    step_normalVote hr2 (i := 1) (b := b1Fin4) (qc := .genesis)
      ⟨h1F, trivial, by simpa [hv2_1, s0, b1Fin4] using hsub12 hp1,
        (sendPrepareNCondition_iff ..).mpr (by simp [hv2_1, s0, b1Fin4])⟩
  have hv3_0 : s3.validators 0 = s2.validators 0 := hs3_o 0 (by decide)
  have hv3_2 : s3.validators 2 = s0.validators 2 := (hs3_o 2 (by decide)).trans hv2_2
  obtain ⟨s4, hr4, hsub34, hvn1_2, hopt2, hs4_2, hs4_o⟩ :=
    step_normalVote_optPropose hr3 (i := 2) (b := b1Fin4) (qc := .genesis) 20
      (by simp [hv3_2, s0, fin4Leader])
      ⟨h2F, trivial,
        by simpa [hv3_2, s0, b1Fin4] using hsub23 (hsub12 hp1),
        (sendPrepareNCondition_iff ..).mpr (by simp [hv3_2, s0, b1Fin4])⟩
  have hv4_0 : s4.validators 0 = { s0.validators 0 with normalVoteView := 1 } := by
    rw [hs4_o 0 (by decide), hv3_0, hs2_0, hv1_0, happGen]; simp [s0]
  have hv4_1 : s4.validators 1 = { s0.validators 1 with normalVoteView := 1 } := by
    rw [hs4_o 1 (by decide), hs3_1, hv2_1, happGen]; simp [s0]
  have hv4_2 : s4.validators 2 = { s0.validators 2 with normalVoteView := 1 } := by
    rw [hs4_2, hv3_2, happGen]; simp [s0]
  have hqc1_4 : qc1Fin4.ValidIn qs s4.network := by
    refine ⟨by decide, rfl, hQmem, fun q hq => ?_⟩
    simp only [fin4Honest, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hsub34 (hsub23 (by simpa [hv1_0, s0] using hvn1_0))
    · exact hsub34 (by simpa [hv2_1, s0] using hvn1_1)
    · simpa [hv3_2, s0] using hvn1_2
  have hopt2_4 : MoonshotMsg.proposeOpt 2 b2Fin4 ∈ s4.network := by
    simpa [hv3_2, s0, b2Fin4] using hopt2
  -- View 2: validators 0, 1, 2 process `qc1Fin4` and cast optimistic votes for `b2Fin4`.
  obtain ⟨s5, hr5, hsub45, hs5_0, hs5_o⟩ := step_qcProcessing hr4 (i := 0) (qc := qc1Fin4)
    ⟨h0F, hqc1_4⟩
  obtain ⟨s6, hr6, hsub56, hs6_1, hs6_o⟩ := step_qcProcessing hr5 (i := 1) (qc := qc1Fin4)
    ⟨h1F, hqc1_4.mono hsub45⟩
  obtain ⟨s7, hr7, hsub67, hs7_2, hs7_o⟩ := step_qcProcessing hr6 (i := 2) (qc := qc1Fin4)
    ⟨h2F, hqc1_4.mono (hsub45.trans hsub56)⟩
  have hsub47 : s4.network ⊆ s7.network := hsub45.trans (hsub56.trans hsub67)
  have hv7_0 : s7.validators 0 = applyQC { s0.validators 0 with normalVoteView := 1 } qc1Fin4 := by
    rw [hs7_o 0 (by decide), hs6_o 0 (by decide), hs5_0, hv4_0]
  have hv7_1 : s7.validators 1 = applyQC { s0.validators 1 with normalVoteView := 1 } qc1Fin4 := by
    rw [hs7_o 1 (by decide), hs6_1, hs5_o 1 (by decide), hv4_1]
  have hv7_2 : s7.validators 2 = applyQC { s0.validators 2 with normalVoteView := 1 } qc1Fin4 := by
    rw [hs7_2, hs6_o 2 (by decide), hs5_o 2 (by decide), hv4_2]
  obtain ⟨s8, hr8, hsub78, hvo2_0, hs8_0, hs8_o⟩ := step_optVote hr7 (i := 0) (b := b2Fin4)
    ⟨h0F, by simpa [hv7_0, s0, qc1Fin4] using hsub47 hopt2_4,
      by simp [hv7_0, s0, qc1Fin4, b2Fin4], by simp [hv7_0, s0, qc1Fin4],
      by simp [hv7_0, s0, qc1Fin4], by simp [hv7_0, s0, qc1Fin4],
      by simp [hv7_0, s0, qc1Fin4, b2Fin4], by simp [hv7_0, s0, qc1Fin4],
      by simp [hv7_0, s0, qc1Fin4], by simp [hv7_0, s0, qc1Fin4]⟩
  have hv8_1 : s8.validators 1 = s7.validators 1 := hs8_o 1 (by decide)
  have hv8_2 : s8.validators 2 = s7.validators 2 := hs8_o 2 (by decide)
  obtain ⟨s9, hr9, hsub89, hvo2_1, hs9_1, hs9_o⟩ := step_optVote hr8 (i := 1) (b := b2Fin4)
    ⟨h1F, by simpa [hv8_1, hv7_1, s0, qc1Fin4] using hsub78 (hsub47 hopt2_4),
      by simp [hv8_1, hv7_1, s0, qc1Fin4, b2Fin4], by simp [hv8_1, hv7_1, s0, qc1Fin4],
      by simp [hv8_1, hv7_1, s0, qc1Fin4], by simp [hv8_1, hv7_1, s0, qc1Fin4],
      by simp [hv8_1, hv7_1, s0, qc1Fin4, b2Fin4], by simp [hv8_1, hv7_1, s0, qc1Fin4],
      by simp [hv8_1, hv7_1, s0, qc1Fin4], by simp [hv8_1, hv7_1, s0, qc1Fin4]⟩
  have hv9_2 : s9.validators 2 = s7.validators 2 := (hs9_o 2 (by decide)).trans hv8_2
  obtain ⟨s10, hr10, hsub910, hvo2_2, hs10_2, hs10_o⟩ := step_optVote hr9 (i := 2) (b := b2Fin4)
    ⟨h2F, by simpa [hv9_2, hv7_2, s0, qc1Fin4] using hsub89 (hsub78 (hsub47 hopt2_4)),
      by simp [hv9_2, hv7_2, s0, qc1Fin4, b2Fin4], by simp [hv9_2, hv7_2, s0, qc1Fin4],
      by simp [hv9_2, hv7_2, s0, qc1Fin4], by simp [hv9_2, hv7_2, s0, qc1Fin4],
      by simp [hv9_2, hv7_2, s0, qc1Fin4, b2Fin4], by simp [hv9_2, hv7_2, s0, qc1Fin4],
      by simp [hv9_2, hv7_2, s0, qc1Fin4], by simp [hv9_2, hv7_2, s0, qc1Fin4]⟩
  have hsub410 : s4.network ⊆ s10.network := hsub47.trans (hsub78.trans (hsub89.trans hsub910))
  have hqc1_10 : qc1Fin4.ValidIn qs s10.network := hqc1_4.mono hsub410
  have hqc2_10 : qc2Fin4.ValidIn qs s10.network := by
    refine ⟨by decide, rfl, hQmem, fun q hq => ?_⟩
    simp only [fin4Honest, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hsub910 (hsub89 (by simpa [hv7_0, s0, qc1Fin4] using hvo2_0))
    · exact hsub910 (by simpa [hv8_1, hv7_1, s0, qc1Fin4] using hvo2_1)
    · simpa [hv9_2, hv7_2, s0, qc1Fin4] using hvo2_2
  have hv10_0 :
      s10.validators 0 = { s7.validators 0 with optVoteView := 2, optVoteBlock := b2Fin4 } := by
    rw [hs10_o 0 (by decide), hs9_o 0 (by decide), hs8_0]; simp [hv7_0, s0, qc1Fin4]
  have hv10_1 :
      s10.validators 1 = { s7.validators 1 with optVoteView := 2, optVoteBlock := b2Fin4 } := by
    rw [hs10_o 1 (by decide), hs9_1, hv8_1]; simp [hv7_1, s0, qc1Fin4]
  have hv10_2 :
      s10.validators 2 = { s7.validators 2 with optVoteView := 2, optVoteBlock := b2Fin4 } := by
    rw [hs10_2, hv9_2]; simp [hv7_2, s0, qc1Fin4]
  -- Direct commit of `b1Fin4` at validator `0` using `(qc1Fin4, qc2Fin4)`.
  obtain ⟨s11, hr11, hsub1011, hs11_0, hs11_o⟩ :=
    step_directCommit hr10 (i := 0) (qc₁ := qc1Fin4) (qc₂ := qc2Fin4)
      ⟨h0F, hqc1_10, hqc2_10, rfl, by simp [qc1Fin4, qc2Fin4, b2Fin4]⟩
  -- View 3: validators 1, 2 process `qc2Fin4`; 0 & 1 expire timers; 2 runs `(f+1)` `timeoutSync`.
  obtain ⟨s12, hr12, hsub1112, hs12_1, hs12_o⟩ :=
    step_qcProcessing hr11 (i := 1) (qc := qc2Fin4) ⟨h1F, hqc2_10.mono hsub1011⟩
  obtain ⟨s13, hr13, hsub1213, hs13_2, hs13_o⟩ :=
    step_qcProcessing hr12 (i := 2) (qc := qc2Fin4) ⟨h2F, hqc2_10.mono (hsub1011.trans hsub1112)⟩
  have hsub1013 : s10.network ⊆ s13.network := hsub1011.trans (hsub1112.trans hsub1213)
  have hv13_0 : s13.validators 0 =
      applyDirectCommit (applyQC (applyQC (s10.validators 0) qc1Fin4) qc2Fin4) b1Fin4 := by
    rw [hs13_o 0 (by decide), hs12_o 0 (by decide), hs11_0]; rfl
  have hv13_1 : s13.validators 1 = applyQC (s10.validators 1) qc2Fin4 := by
    rw [hs13_o 1 (by decide), hs12_1, hs11_o 1 (by decide)]
  have hv13_2 : s13.validators 2 = applyQC (s10.validators 2) qc2Fin4 := by
    rw [hs13_2, hs12_o 2 (by decide), hs11_o 2 (by decide)]
  obtain ⟨s14, hr14, hsub1314, htm0_14, hs14_0, hs14_o⟩ :=
    step_timerExpire_fresh hr13 (i := 0) h0F (by simp [hv13_0, hv10_0, hv7_0, s0])
  have hv14_1 : s14.validators 1 = s13.validators 1 := hs14_o 1 (by decide)
  have hv14_2 : s14.validators 2 = s13.validators 2 := hs14_o 2 (by decide)
  obtain ⟨s15, hr15, hsub1415, htm1_15, hs15_1, hs15_o⟩ :=
    step_timerExpire_fresh hr14 (i := 1) h1F (by simp [hv14_1, hv13_1, hv10_1, hv7_1, s0])
  have hv15_0 : s15.validators 0 = s14.validators 0 := hs15_o 0 (by decide)
  have hv15_2 : s15.validators 2 = s13.validators 2 := (hs15_o 2 (by decide)).trans hv14_2
  have hsub1015 : s10.network ⊆ s15.network := hsub1013.trans (hsub1314.trans hsub1415)
  have hqc2_15 : qc2Fin4.ValidIn qs s15.network := hqc2_10.mono hsub1015
  have htm0_v15 : tm0Fin4.ValidIn qs s15.network := by
    refine ⟨by decide, ?_, hqc2_15, by decide⟩
    exact hsub1415 (by simpa [tm0Fin4, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4] using htm0_14)
  have htm1_v15 : tm1Fin4.ValidIn qs s15.network := by
    refine ⟨by decide, ?_, hqc2_15, by decide⟩
    simpa [tm1Fin4, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4] using htm1_15
  obtain ⟨s16, hr16, hsub1516, htm2_16, hs16_2, hs16_o⟩ :=
    step_timeoutSync hr15 (i := 2) (v' := 3) (tms := {tm0Fin4, tm1Fin4})
      ⟨h2F, by simp [hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4],
        by simp [hv15_2, hv13_2, hv10_2, hv7_2, s0],
        fun tm htm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at htm
          rcases htm with rfl | rfl
          · exact ⟨rfl, htm0_v15⟩
          · exact ⟨rfl, htm1_v15⟩,
        by simp [tm0Fin4, tm1Fin4]⟩
  have hv16_0 : s16.validators 0 = s14.validators 0 := (hs16_o 0 (by decide)).trans hv15_0
  have hv16_1 : s16.validators 1 = s15.validators 1 := hs16_o 1 (by decide)
  have htm2_v16 : tm2Fin4.ValidIn qs s16.network := by
    refine ⟨by decide, ?_, hqc2_15.mono hsub1516, by decide⟩
    simpa [tm2Fin4, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4] using htm2_16
  have htc3_16 : tc3Fin4.ValidIn qs s16.network := by
    refine ⟨by decide, ?_, fun tm htm => ?_⟩
    · have himg : tc3Fin4.msgs.image TimeoutMsg.sender = fin4Honest := by
        simp [tc3Fin4, tm0Fin4, tm1Fin4, tm2Fin4, fin4Honest]
      rw [himg]; exact hQmem
    · simp only [tc3Fin4, Finset.mem_insert, Finset.mem_singleton] at htm
      rcases htm with rfl | rfl | rfl
      · exact ⟨rfl, htm0_v15.mono hsub1516⟩
      · exact ⟨rfl, htm1_v15.mono hsub1516⟩
      · exact ⟨rfl, htm2_v16⟩
  have hhi3 : HighestQC tc3Fin4 qc2Fin4 := by
    refine ⟨⟨tm0Fin4, by simp [tc3Fin4], rfl⟩, fun tm htm => ?_⟩
    simp only [tc3Fin4, Finset.mem_insert, Finset.mem_singleton] at htm
    rcases htm with rfl | rfl | rfl <;> exact le_rfl
  -- View 4: fallback proposal by leader 4 (= 0) and fallback votes by {0, 1, 2}.
  obtain ⟨s17, hr17, hsub1617, hpf4, hs17_0, hs17_o⟩ :=
    step_proposeFallback hr16 40 (v := 4) (highQC := qc2Fin4) (tc := tc3Fin4)
      ⟨by decide, by decide, htc3_16, rfl, hhi3,
        by simp [fin4Leader, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4]⟩
  have hv17_0 : s17.validators 0 = applyQC (applyTC (s16.validators 0) tc3Fin4) qc2Fin4 := by
    simpa [fin4Leader] using hs17_0
  have hv17_1 : s17.validators 1 = s16.validators 1 := hs17_o 1 (by decide)
  have hv17_2 : s17.validators 2 = s16.validators 2 := hs17_o 2 (by decide)
  have htc3_17 : tc3Fin4.ValidIn qs s17.network := htc3_16.mono hsub1617
  have hpf4_17 : MoonshotMsg.proposeFallback 4 b4Fin4 qc2Fin4 tc3Fin4 ∈ s17.network := by
    simpa [b4Fin4, qc2Fin4] using hpf4
  obtain ⟨s18, hr18, hsub1718, hvf4_0, hs18_0, hs18_o⟩ :=
    step_fallbackVote hr17 (i := 0) (b := b4Fin4) (highQC := qc2Fin4) (tc := tc3Fin4)
      ⟨h0F, htc3_17, hhi3,
        by simpa [hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4]
          using hpf4_17,
        by simp [hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4,
          b4Fin4],
        by simp [hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4],
        by simp [hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4],
        by simp [hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4],
        by simp [hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4],
        by simp [qc2Fin4, b4Fin4],
        by simp [hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4]⟩
  have hv18_1 : s18.validators 1 = s16.validators 1 := (hs18_o 1 (by decide)).trans hv17_1
  have hv18_2 : s18.validators 2 = s16.validators 2 := (hs18_o 2 (by decide)).trans hv17_2
  obtain ⟨s19, hr19, hsub1819, hvf4_1, hs19_1, hs19_o⟩ :=
    step_fallbackVote hr18 (i := 1) (b := b4Fin4) (highQC := qc2Fin4) (tc := tc3Fin4)
      ⟨h1F, htc3_17.mono hsub1718, hhi3,
        by simpa [hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4,
          tc3Fin4] using hsub1718 hpf4_17,
        by simp [hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4,
          tc3Fin4, b4Fin4],
        by simp [hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4,
          tc3Fin4],
        by simp [hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4,
          tc3Fin4],
        by simp [hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4,
          tc3Fin4],
        by simp [hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4,
          tc3Fin4],
        by simp [qc2Fin4, b4Fin4],
        by simp [hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4,
          tc3Fin4]⟩
  have hv19_0 : s19.validators 0 = s18.validators 0 := hs19_o 0 (by decide)
  have hv19_2 : s19.validators 2 = s16.validators 2 := (hs19_o 2 (by decide)).trans hv18_2
  obtain ⟨s20, hr20, hsub1920, hvf4_2, hs20_2, hs20_o⟩ :=
    step_fallbackVote hr19 (i := 2) (b := b4Fin4) (highQC := qc2Fin4) (tc := tc3Fin4)
      ⟨h2F, htc3_17.mono (hsub1718.trans hsub1819), hhi3,
        by simpa [hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4]
          using hsub1819 (hsub1718 hpf4_17),
        by simp [hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4,
          b4Fin4],
        by simp [hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4],
        by simp [hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4],
        by simp [hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4],
        by simp [hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4],
        by simp [qc2Fin4, b4Fin4],
        by simp [hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4]⟩
  have hv20_0 : s20.validators 0 = s18.validators 0 := (hs20_o 0 (by decide)).trans hv19_0
  have hv20_1 : s20.validators 1 = s19.validators 1 := hs20_o 1 (by decide)
  have hqc4_20 : qc4Fin4.ValidIn qs s20.network := by
    refine ⟨by decide, rfl, hQmem, fun q hq => ?_⟩
    simp only [fin4Honest, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hsub1920 (hsub1819 (by simpa [hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0,
        qc1Fin4, qc2Fin4, tc3Fin4] using hvf4_0))
    · exact hsub1920 (by simpa [hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0,
        qc1Fin4, qc2Fin4, tc3Fin4] using hvf4_1)
    · simpa [hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4]
        using hvf4_2
  -- View 5: normal proposal by leader 5 (= 1), normal votes by {0, 1, 2}, and direct commit of
  -- `b4Fin4` (indirectly committing `b2Fin4`, `b1Fin4`) at validator `1`.
  obtain ⟨s21, hr21, hsub2021, hpn5, hs21_1, hs21_o⟩ :=
    step_proposeNormal hr20 50 (v := 5) (qc := qc4Fin4)
      ⟨by decide, by decide, hqc4_20, rfl,
        by simp [fin4Leader, hv20_1, hs19_1, hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1,
          hv7_1, s0, qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4]⟩
  have hv21_0 : s21.validators 0 = s20.validators 0 := hs21_o 0 (by decide)
  have hv21_1 : s21.validators 1 = applyQC (s20.validators 1) qc4Fin4 := by
    simpa [fin4Leader] using hs21_1
  have hv21_2 : s21.validators 2 = s20.validators 2 := hs21_o 2 (by decide)
  have hqc4_21 : qc4Fin4.ValidIn qs s21.network := hqc4_20.mono hsub2021
  have hpn5_21 : MoonshotMsg.proposeNormal 5 b5Fin4 qc4Fin4 ∈ s21.network := by
    simpa [b5Fin4, qc4Fin4] using hpn5
  obtain ⟨s22, hr22, hsub2122, hvn5_0, hs22_0, hs22_o⟩ :=
    step_normalVote hr21 (i := 0) (b := b5Fin4) (qc := qc4Fin4)
      ⟨h0F, hqc4_21,
        by simpa [hv21_0, hv20_0, hs18_0, hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0, s0,
          qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4] using hpn5_21,
        (sendPrepareNCondition_iff ..).mpr (by simp [hv21_0, hv20_0, hs18_0, hv17_0, hv16_0,
          hs14_0, hv13_0, hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4, b5Fin4])⟩
  have hv22_1 : s22.validators 1 = s21.validators 1 := hs22_o 1 (by decide)
  have hv22_2 : s22.validators 2 = s21.validators 2 := hs22_o 2 (by decide)
  obtain ⟨s23, hr23, hsub2223, hvn5_1, hs23_1, hs23_o⟩ :=
    step_normalVote hr22 (i := 1) (b := b5Fin4) (qc := qc4Fin4)
      ⟨h1F, hqc4_21.mono hsub2122,
        by simpa [hv22_1, hv21_1, hv20_1, hs19_1, hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1,
          hv7_1, s0, qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4] using hsub2122 hpn5_21,
        (sendPrepareNCondition_iff ..).mpr (by simp [hv22_1, hv21_1, hv20_1, hs19_1, hv18_1,
          hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4,
          b5Fin4])⟩
  have hv23_0 : s23.validators 0 = s22.validators 0 := hs23_o 0 (by decide)
  have hv23_2 : s23.validators 2 = s21.validators 2 := (hs23_o 2 (by decide)).trans hv22_2
  obtain ⟨s24, hr24, hsub2324, hvn5_2, _, hs24_o⟩ :=
    step_normalVote hr23 (i := 2) (b := b5Fin4) (qc := qc4Fin4)
      ⟨h2F, hqc4_21.mono (hsub2122.trans hsub2223),
        by simpa [hv23_2, hv21_2, hs20_2, hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0,
          qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4] using hsub2223 (hsub2122 hpn5_21),
        (sendPrepareNCondition_iff ..).mpr (by simp [hv23_2, hv21_2, hs20_2, hv19_2, hs16_2,
          hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4, b5Fin4])⟩
  have hsub2124 : s21.network ⊆ s24.network := hsub2122.trans (hsub2223.trans hsub2324)
  have hqc4_24 : qc4Fin4.ValidIn qs s24.network := hqc4_21.mono hsub2124
  have hqc5_24 : qc5Fin4.ValidIn qs s24.network := by
    refine ⟨by decide, rfl, hQmem, fun q hq => ?_⟩
    simp only [fin4Honest, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hsub2324 (hsub2223 (by simpa [hv21_0, hv20_0, hs18_0, hv17_0, hv16_0, hs14_0, hv13_0,
        hv10_0, hv7_0, s0, qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4] using hvn5_0))
    · exact hsub2324 (by simpa [hv22_1, hv21_1, hv20_1, hs19_1, hv18_1, hv16_1, hs15_1, hv14_1,
        hv13_1, hv10_1, hv7_1, s0, qc1Fin4, qc2Fin4, tc3Fin4, qc4Fin4] using hvn5_1)
    · simpa [hv23_2, hv21_2, hs20_2, hv19_2, hs16_2, hv15_2, hv13_2, hv10_2, hv7_2, s0, qc1Fin4,
        qc2Fin4, tc3Fin4, qc4Fin4] using hvn5_2
  obtain ⟨s25, hr25, hsub2425, hs25_1, hs25_o⟩ :=
    step_directCommit hr24 (i := 1) (qc₁ := qc4Fin4) (qc₂ := qc5Fin4)
      ⟨h1F, hqc4_24, hqc5_24, rfl, by simp [qc4Fin4, qc5Fin4, b5Fin4]⟩
  -- Network monotonicity chain to `s25` and committed blockchains at validators `0` and `1`.
  have hsub1625 : s16.network ⊆ s25.network :=
    hsub1617.trans (hsub1718.trans (hsub1819.trans (hsub1920.trans
      (hsub2021.trans (hsub2124.trans hsub2425)))))
  have hsub1025 : s10.network ⊆ s25.network := hsub1015.trans (hsub1516.trans hsub1625)
  have hbc0 : localBlockchain s25 0 = [Block.genesis, b1Fin4] := by
    rw [localBlockchain_eq, hs25_o 0 (by decide), hs24_o 0 (by decide), hv23_0, hs22_0, hv21_0,
      hv20_0, hs18_0, hv17_0, hv16_0, hs14_0, hv13_0, hv10_0, hv7_0]
    simp [s0, b1Fin4]
  have hbc1 : localBlockchain s25 1 = [Block.genesis, b1Fin4, b2Fin4, b4Fin4] := by
    rw [localBlockchain_eq, hs25_1, hs24_o 1 (by decide), hs23_1, hv22_1, hv21_1, hv20_1, hs19_1,
      hv18_1, hv16_1, hs15_1, hv14_1, hv13_1, hv10_1, hv7_1]
    simp [s0, qc4Fin4, b1Fin4, b2Fin4, b4Fin4]
  have hbp : BlockchainPrefix s25 0 1 := by
    rcases full_safety hqi hr25 h0F h1F with h01 | h10
    · exact h01
    · have hlen := h10.1.height_le
      have h0eq : (s25.validators 0).latestCommitted = b1Fin4 :=
        Block.chain_injective (by
          rw [localBlockchain_eq] at hbc0
          simpa [b1Fin4] using hbc0)
      have h1eq : (s25.validators 1).latestCommitted = b4Fin4 :=
        Block.chain_injective (by
          rw [localBlockchain_eq] at hbc1
          simpa [b1Fin4, b2Fin4, b4Fin4] using hbc1)
      rw [h0eq, h1eq] at hlen
      simp [b1Fin4, b2Fin4, b4Fin4] at hlen
  exact ⟨by decide, by decide, h0F, h1F, hqi, fin4Leader, s25, b1Fin4, b2Fin4, b4Fin4,
    qc1Fin4, qc2Fin4, qc4Fin4, qc5Fin4, tc3Fin4,
    hr25, hqc1_10.mono hsub1025, rfl, rfl, hqc2_10.mono hsub1025, rfl, rfl,
    htc3_16.mono hsub1625, rfl, hqc4_24.mono hsub2425, rfl, rfl, hqc5_24.mono hsub2425, rfl,
    hbc0, hbc1, hbp⟩

/-! ### Negative threshold-sharpness fork counterexample on `Fin 3` (`n = 3f = 3`, `f = 1`) -/

private def fin3Leader (_ : ℕ) : Fin 3 := 2

private def bLeftFin3 : Block Bool := Block.mk 1 Block.genesis false

private def bRightFin3 : Block Bool := Block.mk 1 Block.genesis true

private def bLeft2Fin3 : Block Bool := Block.mk 2 bLeftFin3 false

private def bRight2Fin3 : Block Bool := Block.mk 2 bRightFin3 true

private def qc1LeftFin3 : QuorumCert (Fin 3) Bool :=
  QuorumCert.mk .normal 1 bLeftFin3 {0, 2}

private def qc1RightFin3 : QuorumCert (Fin 3) Bool :=
  QuorumCert.mk .normal 1 bRightFin3 {1, 2}

private def qc2LeftFin3 : QuorumCert (Fin 3) Bool :=
  QuorumCert.mk .normal 2 bLeft2Fin3 {0, 2}

private def qc2RightFin3 : QuorumCert (Fin 3) Bool :=
  QuorumCert.mk .normal 2 bRight2Fin3 {1, 2}

/-- Sharpness of `3 * f < Fintype.card P` (`HasQuorumIntersection`) for Pipelined Moonshot safety:
on `Fin 3` with `f = 1` (`Fintype.card (Fin 3) = 3 * 1`), Byzantine set `F = {2}` (`F.card ≤ 1`),
and quorum threshold `|P| - f = 2`, there exists a reachable state in which honest validators
`0 ∉ F` and `1 ∉ F` commit divergent blockchains `[genesis, Block.mk 1 genesis false]` and
`[genesis, Block.mk 1 genesis true]`, violating both `localBlockchain` prefix safety and IVy's
`BlockchainPrefix` safety invariant. -/
theorem exists_moonshot_fork_fin3 :
    let qs := thresholdQuorums (Fin 3) 2
    let F : Finset (Fin 3) := {2}
    Fintype.card (Fin 3) = 3 * 1 ∧ F.card ≤ 1 ∧ (0 : Fin 3) ∉ F ∧ (1 : Fin 3) ∉ F ∧
      ∃ (leader : ℕ → Fin 3) (st : MoonshotState (Fin 3) Bool),
        MoonshotReachable qs leader 1 F st ∧
        localBlockchain st 0 = [Block.genesis, Block.mk 1 Block.genesis false] ∧
        localBlockchain st 1 = [Block.genesis, Block.mk 1 Block.genesis true] ∧
        ¬ (localBlockchain st 0 <+: localBlockchain st 1 ∨
            localBlockchain st 1 <+: localBlockchain st 0) ∧
        ¬ (BlockchainPrefix st 0 1 ∨ BlockchainPrefix st 1 0) := by
  intro qs F
  have h0F : (0 : Fin 3) ∉ F := by decide
  have h1F : (1 : Fin 3) ∉ F := by decide
  have h2F : (2 : Fin 3) ∈ F := by decide
  have hQ02 : ({0, 2} : Finset (Fin 3)) ∈ qs.quorums := mem_thresholdQuorums_iff.mpr (by decide)
  have hQ12 : ({1, 2} : Finset (Fin 3)) ∈ qs.quorums := mem_thresholdQuorums_iff.mpr (by decide)
  let s0 := initMoonshotState (Fin 3) Bool
  have h0 : MoonshotReachable qs fin3Leader 1 F s0 := .init
  have happGen : ∀ i : Fin 3, applyQC (s0.validators i) .genesis = s0.validators i :=
    fun i => applyQC_eq_self (by simp [s0]) (by simp [s0])
  obtain ⟨s1, hr1, _, hp1L, hv1⟩ :=
    step_byzSend h0 (m := .proposeNormal 1 bLeftFin3 .genesis) h2F
  obtain ⟨s2, hr2, hsub12, hp1R, hv2⟩ :=
    step_byzSend hr1 (m := .proposeNormal 1 bRightFin3 .genesis) h2F
  obtain ⟨s3, hr3, hsub23, hv1L_0, hs3_0, hs3_o⟩ :=
    step_normalVote hr2 (i := 0) (b := bLeftFin3) (qc := .genesis)
      ⟨h0F, trivial, by simpa [hv2, hv1, s0] using hsub12 hp1L,
        (sendPrepareNCondition_iff ..).mpr (by simp [hv2, hv1, s0, bLeftFin3])⟩
  obtain ⟨s4, hr4, hsub34, hv1L_2, hv4⟩ :=
    step_byzSend hr3 (m := .vote .normal 1 bLeftFin3 2) h2F
  have hv4_1 : s4.validators 1 = s0.validators 1 := by
    rw [hv4, hs3_o 1 (by decide), hv2, hv1]
  obtain ⟨s5, hr5, hsub45, hv1R_1, hs5_1, hs5_o⟩ :=
    step_normalVote hr4 (i := 1) (b := bRightFin3) (qc := .genesis)
      ⟨h1F, trivial,
        by simpa [hv4_1, s0] using hsub34 (hsub23 hp1R),
        (sendPrepareNCondition_iff ..).mpr (by simp [hv4_1, s0, bRightFin3])⟩
  obtain ⟨s6, hr6, hsub56, hv1R_2, hv6⟩ :=
    step_byzSend hr5 (m := .vote .normal 1 bRightFin3 2) h2F
  have hqc1L_6 : qc1LeftFin3.ValidIn qs s6.network := by
    refine ⟨by decide, rfl, hQ02, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hsub56 (hsub45 (hsub34 (by simpa [hv2, hv1, s0] using hv1L_0)))
    · exact hsub56 (hsub45 hv1L_2)
  have hqc1R_6 : qc1RightFin3.ValidIn qs s6.network := by
    refine ⟨by decide, rfl, hQ12, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hsub56 (by simpa [hv4_1, s0] using hv1R_1)
    · exact hv1R_2
  obtain ⟨s7, hr7, hsub67, hp2L, hv7⟩ :=
    step_byzSend hr6 (m := .proposeNormal 2 bLeft2Fin3 qc1LeftFin3) h2F
  obtain ⟨s8, hr8, hsub78, hp2R, hv8⟩ :=
    step_byzSend hr7 (m := .proposeNormal 2 bRight2Fin3 qc1RightFin3) h2F
  have hsub68 : s6.network ⊆ s8.network := hsub67.trans hsub78
  have hv8_0 : s8.validators 0 = { s0.validators 0 with normalVoteView := 1 } := by
    rw [hv8, hv7, hv6, hs5_o 0 (by decide), hv4, hs3_0, hv2, hv1, happGen]; simp [s0]
  have hv8_1 : s8.validators 1 = { s0.validators 1 with normalVoteView := 1 } := by
    rw [hv8, hv7, hv6, hs5_1, hv4_1, happGen]; simp [s0]
  obtain ⟨s9, hr9, hsub89, hv2L_0, hs9_0, hs9_o⟩ :=
    step_normalVote hr8 (i := 0) (b := bLeft2Fin3) (qc := qc1LeftFin3)
      ⟨h0F, hqc1L_6.mono hsub68,
        by simpa [hv8_0, s0, qc1LeftFin3] using hsub78 hp2L,
        (sendPrepareNCondition_iff ..).mpr (by simp [hv8_0, s0, qc1LeftFin3, bLeft2Fin3])⟩
  obtain ⟨s10, hr10, hsub910, hv2L_2, hv10⟩ :=
    step_byzSend hr9 (m := .vote .normal 2 bLeft2Fin3 2) h2F
  have hv10_1 : s10.validators 1 = s8.validators 1 := by
    rw [hv10, hs9_o 1 (by decide)]
  obtain ⟨s11, hr11, hsub1011, hv2R_1, hs11_1, hs11_o⟩ :=
    step_normalVote hr10 (i := 1) (b := bRight2Fin3) (qc := qc1RightFin3)
      ⟨h1F, hqc1R_6.mono (hsub68.trans (hsub89.trans hsub910)),
        by simpa [hv10_1, hv8_1, s0, qc1RightFin3] using hsub910 (hsub89 hp2R),
        (sendPrepareNCondition_iff ..).mpr (by simp [hv10_1, hv8_1, s0, qc1RightFin3, bRight2Fin3])⟩
  obtain ⟨s12, hr12, hsub1112, hv2R_2, hv12⟩ :=
    step_byzSend hr11 (m := .vote .normal 2 bRight2Fin3 2) h2F
  have hsub812 : s8.network ⊆ s12.network :=
    hsub89.trans (hsub910.trans (hsub1011.trans hsub1112))
  have hqc2L_12 : qc2LeftFin3.ValidIn qs s12.network := by
    refine ⟨by decide, rfl, hQ02, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hsub1112 (hsub1011 (hsub910 (by simpa [hv8_0, s0, qc1LeftFin3] using hv2L_0)))
    · exact hsub1112 (hsub1011 hv2L_2)
  have hqc2R_12 : qc2RightFin3.ValidIn qs s12.network := by
    refine ⟨by decide, rfl, hQ12, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hsub1112 (by simpa [hv10_1, hv8_1, s0, qc1RightFin3] using hv2R_1)
    · exact hv2R_2
  obtain ⟨s13, hr13, hsub1213, hs13_0, hs13_o⟩ :=
    step_directCommit hr12 (i := 0) (qc₁ := qc1LeftFin3) (qc₂ := qc2LeftFin3)
      ⟨h0F, hqc1L_6.mono (hsub68.trans hsub812), hqc2L_12, rfl,
        by simp [qc1LeftFin3, qc2LeftFin3, bLeft2Fin3]⟩
  obtain ⟨s14, hr14, _, hs14_1, hs14_o⟩ :=
    step_directCommit hr13 (i := 1) (qc₁ := qc1RightFin3) (qc₂ := qc2RightFin3)
      ⟨h1F, hqc1R_6.mono ((hsub68.trans hsub812).trans hsub1213), hqc2R_12.mono hsub1213, rfl,
        by simp [qc1RightFin3, qc2RightFin3, bRight2Fin3]⟩
  have hbc0 : localBlockchain s14 0 = [Block.genesis, Block.mk 1 Block.genesis false] := by
    rw [localBlockchain_eq, hs14_o 0 (by decide), hs13_0, hv12, hs11_o 0 (by decide), hv10, hs9_0,
      hv8_0]
    simp [s0, qc1LeftFin3, bLeftFin3]
  have hbc1 : localBlockchain s14 1 = [Block.genesis, Block.mk 1 Block.genesis true] := by
    rw [localBlockchain_eq, hs14_1, hs13_o 1 (by decide), hv12, hs11_1, hv10_1, hv8_1]
    simp [s0, qc1RightFin3, bRightFin3]
  have hnot_pre : ¬ (localBlockchain s14 0 <+: localBlockchain s14 1 ∨
      localBlockchain s14 1 <+: localBlockchain s14 0) := by
    rw [hbc0, hbc1]
    rintro (⟨t, ht⟩ | ⟨t, ht⟩) <;> simp at ht
  have hnot_bp : ¬ (BlockchainPrefix s14 0 1 ∨ BlockchainPrefix s14 1 0) := by
    rintro (h | h)
    · exact hnot_pre (Or.inl (isAncestor_iff_chain_isPrefix.mp h.1))
    · exact hnot_pre (Or.inr (isAncestor_iff_chain_isPrefix.mp h.1))
  exact ⟨by decide, by decide, h0F, h1F, fin3Leader, s14, hr14, hbc0, hbc1, hnot_pre, hnot_bp⟩

end Papers.arxiv_2403_16637
