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

public import Papers.arxiv_2403_16637.Invariants

/-!
# Quorum Invariants and Safety Proof of Pipelined Moonshot

This module completes the five-stage inductive safety proof of Pipelined Moonshot following
M. Praveen, Raghavendra Ramesh, and Isaac Doidge, *Formally Verifying the Safety of Pipelined
Moonshot Consensus Protocol* (`arXiv:2403.16637`, Sections 3, 4.2, 4.3, and Appendix A).

## Main results

* `Papers.arxiv_2403_16637.optQC_not_with_tc`: mutual exclusion between an optimistic QC in
  view `v` and a timeout certificate in view `v - 1`.
* `Papers.arxiv_2403_16637.qc_unique_per_view`: uniqueness of certified blocks per view across
  all three vote kinds (`opt`, `normal`, `fallback`).
* `Papers.arxiv_2403_16637.certified_parent_certified_and_earlier`,
  `Papers.arxiv_2403_16637.normalProposal_parent_view_lt`: strict parent-view ordering
  (`arXiv:2403.16637`, Appendix A `ensure Rp < r_c`).
* `Papers.arxiv_2403_16637.quorum_after_ldc` and
  `Papers.arxiv_2403_16637.quorum_after_ldc_descendant`: Section 4.3 item 1 (isolates
  `quorum_after_ldc` and `quorum_after_ldc_descendant`).
* `Papers.arxiv_2403_16637.all_ancestors_committed`: Section 4.3 item 2.
* `Papers.arxiv_2403_16637.committed_blocks_ancestors`: Section 4.3 item 3.
* `Papers.arxiv_2403_16637.latest_committed_ancestors`: Section 4.3 item 4.
* `Papers.arxiv_2403_16637.full_safety`: Section 4.2 `full_safety` isolate and Section 4.3
  item 5 (`BlockchainPrefix st i j ∨ BlockchainPrefix st j i`).
* `Papers.arxiv_2403_16637.pipelinedMoonshot_safety`,
  `Papers.arxiv_2403_16637.pipelinedMoonshot_smr_agreement`,
  `Papers.arxiv_2403_16637.pipelinedMoonshot_safety_of_thresholdDissemination`,
  `Papers.arxiv_2403_16637.pipelinedMoonshot_safety_byzantine_threshold`,
  `Papers.arxiv_2403_16637.pipelinedMoonshot_safety_three_f_plus_one`: Section 3 *Safety*,
  deterministic SMR state agreement, and concrete `3 * f < |P|` / `n = 3 * f + 1` Byzantine
  threshold safety theorems via `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2403_16637

open Cslib.Distributed.ByzantineQuorum

/-! ### Layer B: Quorum invariants and `quorum_after_ldc_descendant` (Section 4.3 item 1) -/

section QuorumInvariants

variable {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
  {qs : QuorumSystem P} {leader : ℕ → P} {f : ℕ} {F : Finset P}

/-- Under quorum intersection, an optimistic QC in view `v` and a timeout certificate in view
`v - 1` cannot coexist in any reachable state. -/
theorem optQC_not_with_tc (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {v : ℕ} {b : Block Payload} {voters : Finset P} {tc : TimeoutCert P Payload}
    (hopt : (QuorumCert.mk .opt v b voters).ValidIn qs st.network)
    (htc : tc.ValidIn qs st.network) (hv : tc.view + 1 = v) : False := by
  have inv := hst.baseInvariant
  obtain ⟨p, hpv, hptc, hpF⟩ := hqi.exists_honest_inter hopt.2.2.1 htc.2.1
  obtain ⟨tm, htm, hsend⟩ := Finset.mem_image.mp hptc
  have hvote := hopt.2.2.2 p hpv
  have htmValid := htc.2.2 tm htm
  have hntm := (inv.honest_vote_opt v b p hvote hpF).2.2.2.2.2.2 tm htmValid.2.2.1 hsend
  exact hntm (htmValid.1.symm ▸ hv)

/-- Uniqueness of certified blocks within a single view across all three vote types (`opt`,
`normal`, and `fallback`). -/
theorem qc_unique_per_view (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {qc₁ qc₂ : QuorumCert P Payload}
    (h₁ : qc₁.ValidIn qs st.network) (h₂ : qc₂.ValidIn qs st.network)
    (hv : qc₁.view = qc₂.view) : qc₁.block = qc₂.block := by
  have inv := hst.baseInvariant
  cases qc₁ with
  | genesis =>
    cases qc₂ with
    | genesis => rfl
    | mk k₂ v₂ b₂ vs₂ => exact absurd hv.symm (Nat.ne_of_gt h₂.1)
  | mk k₁ v₁ b₁ vs₁ =>
    cases qc₂ with
    | genesis => exact absurd hv (Nat.ne_of_gt h₁.1)
    | mk k₂ v₂ b₂ vs₂ =>
      simp only [QuorumCert.view_mk] at hv
      subst hv
      simp only [QuorumCert.block_mk]
      obtain ⟨p, hp₁, hp₂, hpF⟩ := hqi.exists_honest_inter h₁.2.2.1 h₂.2.2.1
      have hv₁ := h₁.2.2.2 p hp₁
      have hv₂ := h₂.2.2.2 p hp₂
      cases k₁ <;> cases k₂
      · exact inv.honest_vote_opt_unique v₁ b₁ b₂ p hv₁ hv₂ hpF
      · exact inv.honest_vote_opt_normal_eq v₁ b₁ b₂ p hv₁ hv₂ hpF
      · obtain ⟨_, _, _, _, ⟨_, tc, htc, htcv, _, _⟩⟩ := inv.honest_vote_fallback v₁ b₂ p hv₂ hpF
        exact False.elim (optQC_not_with_tc hqi hst h₁ htc htcv)
      · exact (inv.honest_vote_opt_normal_eq v₁ b₂ b₁ p hv₂ hv₁ hpF).symm
      · exact inv.honest_vote_normal_unique v₁ b₁ b₂ p hv₁ hv₂ hpF
      · exact False.elim (inv.honest_vote_normal_not_fallback v₁ b₁ b₂ p hv₁ hv₂ hpF)
      · obtain ⟨_, _, _, _, ⟨_, tc, htc, htcv, _, _⟩⟩ := inv.honest_vote_fallback v₁ b₁ p hv₁ hpF
        exact False.elim (optQC_not_with_tc hqi hst h₂ htc htcv)
      · exact False.elim (inv.honest_vote_normal_not_fallback v₁ b₂ b₁ p hv₂ hv₁ hpF)
      · exact inv.honest_vote_fallback_unique v₁ b₁ b₂ p hv₁ hv₂ hpF

/-- Every valid non-genesis QC certifies a block whose parent has a valid QC at a strictly smaller
view (`arXiv:2403.16637`, Appendix A `ensure Rp < r_c` and Section 4.3). -/
theorem certified_parent_certified_and_earlier (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {qc : QuorumCert P Payload} (hqc : qc.ValidIn qs st.network) (hpos : 0 < qc.view) :
    ∃ qc_p : QuorumCert P Payload,
      qc_p.ValidIn qs st.network ∧ qc_p.view < qc.view ∧ DirectlyExtends qc.block qc_p.block := by
  have inv := hst.baseInvariant
  cases qc with
  | genesis => exact absurd hpos (Nat.lt_irrefl 0)
  | mk k v b vs =>
    simp only [QuorumCert.view_mk, QuorumCert.block_mk]
    obtain ⟨p, hpv, hpF⟩ := hqi.exists_honest_mem hqc.2.2.1
    have hvote := hqc.2.2.2 p hpv
    cases k with
    | opt =>
      obtain ⟨_, _, _, _, _, ⟨qcp, hqcp, hqv, hext⟩, _⟩ := inv.honest_vote_opt v b p hvote hpF
      exact ⟨qcp, hqcp, by omega, hext⟩
    | normal =>
      obtain ⟨_, _, _, _, ⟨qcp, hqcp, hqv, hext⟩⟩ := inv.honest_vote_normal v b p hvote hpF
      exact ⟨qcp, hqcp, by omega, hext⟩
    | fallback =>
      obtain ⟨_, _, _, _, ⟨hqc_hi, tc, htc, htcv, hhi, hext⟩⟩ :=
        inv.honest_vote_fallback v b p hvote hpF
      obtain ⟨hvalid, hlt⟩ := hhi.valid_and_view_lt htc
      exact ⟨hqc_hi, hvalid, by omega, hext⟩

/-- Appendix A assertion (`ensure block_t.parent(b_pr, Bp) & block_t.round(Bp, Rp) -> Rp < r_c`,
`main.tex` lines 495–496): for any normal proposal satisfying `sendPrepareNCondition` with a valid
accompanying QC `qc`, the parent block of `b` has view strictly less than `r.view`. -/
theorem normalProposal_parent_view_lt {P' Payload' : Type*}
    {qs' : QuorumSystem P'} {st : MoonshotState P' Payload'}
    {r : ValidatorState P' Payload'} {b bp : Block Payload'} {qc : QuorumCert P' Payload'}
    (hqc : qc.ValidIn qs' st.network) (hcond : sendPrepareNCondition r b qc)
    (hext : DirectlyExtends b bp) : bp.view < r.view := by
  obtain ⟨_, _, _, _, _, _, hextb, hqcv⟩ := (sendPrepareNCondition_iff ..).mp hcond
  have hbp : bp = qc.block := hext.unique_parent hextb
  rw [hbp, hqc.block_view_eq]
  omega

/-- Isolate `quorum_after_ldc` (`arXiv:2403.16637`, Section 4.3, line 382): if a block `qc₁.block`
is directly committed via valid adjacent-view QCs `(qc₁, qc₂)` with
`DirectlyExtends qc₂.block qc₁.block`, then every block achieving a valid QC `qc` in view
`w ≥ qc₂.view` has a certified parent block with a valid QC of view `r` satisfying
`qc₁.view ≤ r < w`. -/
theorem quorum_after_ldc (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {qc₁ qc₂ qc : QuorumCert P Payload}
    (h₁ : qc₁.ValidIn qs st.network) (h₂ : qc₂.ValidIn qs st.network)
    (hvw : qc₁.view + 1 = qc₂.view) (hext₁₂ : DirectlyExtends qc₂.block qc₁.block)
    (hqc : qc.ValidIn qs st.network) (hw : qc₂.view ≤ qc.view) :
    ∃ qc_p : QuorumCert P Payload,
      qc_p.ValidIn qs st.network ∧
      qc₁.view ≤ qc_p.view ∧ qc_p.view < qc.view ∧
      DirectlyExtends qc.block qc_p.block := by
  have inv := hst.baseInvariant
  by_cases heq : qc.view = qc₂.view
  · have hblk : qc.block = qc₂.block := qc_unique_per_view hqi hst hqc h₂ heq
    exact ⟨qc₁, h₁, le_rfl, by omega, hblk ▸ hext₁₂⟩
  · have hlt : qc₂.view < qc.view := Nat.lt_of_le_of_ne hw (Ne.symm heq)
    cases qc with
    | genesis => exact absurd hlt (Nat.not_lt_zero _)
    | mk k w b vs =>
      simp only [QuorumCert.view_mk] at hlt ⊢
      simp only [QuorumCert.block_mk]
      obtain ⟨p, hpv, hpF⟩ := hqi.exists_honest_mem hqc.2.2.1
      have hvote := hqc.2.2.2 p hpv
      cases k with
      | opt =>
        obtain ⟨_, _, _, _, _, ⟨qcp, hqcp, hqv, hext⟩, _⟩ := inv.honest_vote_opt w b p hvote hpF
        exact ⟨qcp, hqcp, by omega, by omega, hext⟩
      | normal =>
        obtain ⟨_, _, _, _, ⟨qcp, hqcp, hqv, hext⟩⟩ := inv.honest_vote_normal w b p hvote hpF
        exact ⟨qcp, hqcp, by omega, by omega, hext⟩
      | fallback =>
        obtain ⟨_, _, _, _, ⟨hqc_hi, tc, htc, htcv, hhi, hext⟩⟩ :=
          inv.honest_vote_fallback w b p hvote hpF
        obtain ⟨hvalid_hi, hlt_hi⟩ := hhi.valid_and_view_lt htc
        cases qc₂ with
        | genesis => exact absurd hvw (Nat.succ_ne_zero _)
        | mk k₂ v₂ b₂ vs₂ =>
          simp only [QuorumCert.view_mk] at hvw hlt
          simp only [QuorumCert.block_mk] at hext₁₂
          obtain ⟨q, hqv₂, hqtc, hqF⟩ := hqi.exists_honest_inter h₂.2.2.1 htc.2.1
          obtain ⟨tm, htm, hsend⟩ := Finset.mem_image.mp hqtc
          have hvote₂ := h₂.2.2.2 q hqv₂
          have htmValid := htc.2.2 tm htm
          have hv₂_le_tm : v₂ ≤ tm.view := by omega
          have hbp_le_tm := inv.honest_vote_timeout_lock k₂ v₂ b₂ q qc₁.block tm
            hvote₂ hqF hext₁₂ htmValid.2.2.1 hsend hv₂_le_tm
          have htm_le_hi : tm.lock.view ≤ hqc_hi.view := hhi.2 tm htm
          rw [h₁.block_view_eq] at hbp_le_tm
          exact ⟨hqc_hi, hvalid_hi, le_trans hbp_le_tm htm_le_hi, by omega, hext⟩

/-- Isolate `quorum_after_ldc_descendant` (`arXiv:2403.16637`, Section 4.3 item 1, line 349):
if `qc₁.block` is directly committed via valid adjacent-view QCs `(qc₁, qc₂)` with
`DirectlyExtends qc₂.block qc₁.block`, then every block achieving a valid QC in any view
`w ≥ qc₁.view` is a descendant of `qc₁.block`. Proved by strong induction on `w`. -/
theorem quorum_after_ldc_descendant (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {qc₁ qc₂ : QuorumCert P Payload}
    (h₁ : qc₁.ValidIn qs st.network) (h₂ : qc₂.ValidIn qs st.network)
    (hvw : qc₁.view + 1 = qc₂.view) (hext₁₂ : DirectlyExtends qc₂.block qc₁.block) :
    ∀ w : ℕ, qc₁.view ≤ w → ∀ qc : QuorumCert P Payload,
      qc.ValidIn qs st.network → qc.view = w → IsAncestor qc₁.block qc.block := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw qc hqc hqcv
    by_cases hbase : w = qc₁.view
    · have hblk := qc_unique_per_view hqi hst h₁ hqc (by omega)
      rw [hblk]
      exact IsAncestor.refl _
    · have hw₂ : qc₂.view ≤ qc.view := by omega
      obtain ⟨qcp, hqcp, hge, hlt, hext⟩ :=
        quorum_after_ldc hqi hst h₁ h₂ hvw hext₁₂ hqc hw₂
      have hanc := ih qcp.view (by omega) hge qcp hqcp rfl
      exact hanc.trans hext.isAncestor

/-- Any two blocks witnessing a direct commit in a reachable state under quorum intersection are
ancestor-comparable. -/
theorem directCommit_pair_comparable (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {q₁ q₂ r₁ r₂ : QuorumCert P Payload}
    (hq₁ : q₁.ValidIn qs st.network) (hq₂ : q₂.ValidIn qs st.network)
    (hqvw : q₁.view + 1 = q₂.view) (hqext : DirectlyExtends q₂.block q₁.block)
    (hr₁ : r₁.ValidIn qs st.network) (hr₂ : r₂.ValidIn qs st.network)
    (hrvw : r₁.view + 1 = r₂.view) (hrext : DirectlyExtends r₂.block r₁.block) :
    IsAncestor q₁.block r₁.block ∨ IsAncestor r₁.block q₁.block := by
  rcases le_total q₁.view r₁.view with hle | hle
  · exact Or.inl (quorum_after_ldc_descendant hqi hst hq₁ hq₂ hqvw hqext r₁.view hle r₁ hr₁ rfl)
  · exact Or.inr (quorum_after_ldc_descendant hqi hst hr₁ hr₂ hrvw hrext q₁.view hle q₁ hq₁ rfl)

end QuorumInvariants

/-! ### Layer C: Commit invariants and Full Safety (Section 4.3 items 2–5 & Section 3) -/

/-- Commit-chain invariant satisfied by every reachable state under quorum intersection. -/
structure CommitInvariant {P Payload : Type*} [DecidableEq Payload]
    (F : Finset P) (st : MoonshotState P Payload) : Prop where
  /-- Every honest validator's latest committed block is either `genesis` or directly committed. -/
  latest_is_genesis_or_direct : ∀ i, i ∉ F →
    (st.validators i).latestCommitted = .genesis ∨
      (st.validators i).latestCommitted ∈ (st.validators i).directCommitted
  /-- Every honest validator's committed set is exactly the ancestor set of its latest committed
  block. -/
  committed_eq_ancestors_latest : ∀ i, i ∉ F →
    (st.validators i).committed = (st.validators i).latestCommitted.ancestors

section SafetyProofs

variable {P Payload : Type*} [DecidableEq P] [DecidableEq Payload]
  {qs : QuorumSystem P} {leader : ℕ → P} {f : ℕ} {F : Finset P}

private lemma commitInvariant_update_unchanged {st : MoonshotState P Payload}
    (hinv : CommitInvariant F st) (net' : Finset (MoonshotMsg P Payload))
    (i : P) (r' : ValidatorState P Payload)
    (hd : r'.directCommitted = (st.validators i).directCommitted)
    (hc : r'.committed = (st.validators i).committed)
    (hl : r'.latestCommitted = (st.validators i).latestCommitted) :
    CommitInvariant F { network := net', validators := Function.update st.validators i r' } :=
  { latest_is_genesis_or_direct := fun j hj => by
      dsimp only
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, hd, hl]; exact hinv.latest_is_genesis_or_direct j hj
      · rw [Function.update_of_ne hji]; exact hinv.latest_is_genesis_or_direct j hj
    committed_eq_ancestors_latest := fun j hj => by
      dsimp only
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, hc, hl]; exact hinv.committed_eq_ancestors_latest j hj
      · rw [Function.update_of_ne hji]; exact hinv.committed_eq_ancestors_latest j hj }

/-- Under quorum intersection, every reachable Pipelined Moonshot configuration satisfies
`CommitInvariant`. -/
theorem MoonshotReachable.commitInvariant (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st) :
    CommitInvariant F st := by
  induction hst with
  | init =>
    exact
      { latest_is_genesis_or_direct := fun _ _ => Or.inl rfl
        committed_eq_ancestors_latest := fun _ _ => rfl }
  | @step st act hreach ih =>
    cases act with
    | proposeNormal v pl qc =>
      rw [moonshotStep_proposeNormal]
      dsimp only
      split_ifs
      · exact commitInvariant_update_unchanged ih _ _ _
          (applyQC_directCommitted _ _) (applyQC_committed _ _) (applyQC_latestCommitted _ _)
      · exact ih
    | proposeFallback v pl highQC tc =>
      rw [moonshotStep_proposeFallback]
      dsimp only
      split_ifs
      · exact commitInvariant_update_unchanged ih _ _ _
          ((applyQC_directCommitted _ _).trans (applyTC_directCommitted _ _))
          ((applyQC_committed _ _).trans (applyTC_committed _ _))
          ((applyQC_latestCommitted _ _).trans (applyTC_latestCommitted _ _))
      · exact ih
    | qcProcessing i qc =>
      rw [moonshotStep_qcProcessing]
      split_ifs
      · exact commitInvariant_update_unchanged ih _ _ _
          (applyQC_directCommitted _ _) (applyQC_committed _ _) (applyQC_latestCommitted _ _)
      · exact ih
    | optProposalProcessing i b optPayload =>
      rw [moonshotStep_optProposalProcessing]
      dsimp only
      split_ifs
      · exact commitInvariant_update_unchanged ih _ _ _ rfl rfl rfl
      · exact ih
    | normalProposalProcessing i b qc optPayload =>
      rw [moonshotStep_normalProposalProcessing]
      dsimp only
      split_ifs
      · exact commitInvariant_update_unchanged ih _ _ _
          (applyQC_directCommitted _ _) (applyQC_committed _ _) (applyQC_latestCommitted _ _)
      · exact ih
    | fallbackProposalProcessing i b highQC tc optPayload =>
      rw [moonshotStep_fallbackProposalProcessing]
      dsimp only
      split_ifs
      · exact commitInvariant_update_unchanged ih _ _ _
          ((applyQC_directCommitted _ _).trans (applyTC_directCommitted _ _))
          ((applyQC_committed _ _).trans (applyTC_committed _ _))
          ((applyQC_latestCommitted _ _).trans (applyTC_latestCommitted _ _))
      · exact ih
    | timerExpire i =>
      rw [moonshotStep_timerExpire]
      dsimp only
      by_cases hi : i ∉ F
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
        by_cases hnot : (st.validators i).view ∉ (st.validators i).timedOutViews
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hnot)]
          exact commitInvariant_update_unchanged ih _ _ _ rfl rfl rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          exact commitInvariant_update_unchanged ih _ _ _ rfl rfl rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
        exact ih
    | timeoutSync i v' tms =>
      rw [moonshotStep_timeoutSync]
      dsimp only
      split_ifs
      · exact commitInvariant_update_unchanged ih _ _ _ rfl rfl rfl
      · exact ih
    | tcProcessing i tc =>
      rw [moonshotStep_tcProcessing]
      dsimp only
      by_cases hg : i ∉ F ∧ tc.ValidIn qs st.network
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
        by_cases hto : (st.validators i).view ≤ tc.view ∧
            tc.view ∉ (st.validators i).timedOutViews
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hto)]
          exact commitInvariant_update_unchanged ih _ _ _
            (applyTC_directCommitted _ _) (applyTC_committed _ _) (applyTC_latestCommitted _ _)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hto)]
          exact commitInvariant_update_unchanged ih _ _ _
            (applyTC_directCommitted _ _) (applyTC_committed _ _) (applyTC_latestCommitted _ _)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
        exact ih
    | directCommit i qc₁ qc₂ =>
      rw [moonshotStep_directCommit]
      dsimp only
      split_ifs with hg
      · obtain ⟨hi, hqc₁, hqc₂, hvw, hext⟩ := hg
        have hcomp : IsAncestor (st.validators i).latestCommitted qc₁.block ∨
            IsAncestor qc₁.block (st.validators i).latestCommitted := by
          rcases ih.latest_is_genesis_or_direct i hi with hgen | hdir
          · rw [hgen]; exact Or.inl (isAncestor_genesis _)
          · obtain ⟨r₁, r₂, hr₁, hr₂, hrblk, hrvw, hrext⟩ :=
              hreach.baseInvariant.directCommitted_spec i hi _ hdir
            rw [← hrblk]
            exact directCommit_pair_comparable hqi hreach hr₁ hr₂ hrvw hrext hqc₁ hqc₂ hvw hext
        refine
          { latest_is_genesis_or_direct := fun j hj => by
              dsimp only
              by_cases hji : j = i
              · subst hji
                rw [Function.update_self]
                simp only [applyDirectCommit_directCommitted, applyDirectCommit_latestCommitted,
                  applyQC_directCommitted, applyQC_latestCommitted]
                split_ifs
                · exact Or.inr (Finset.mem_insert_self _ _)
                · rcases ih.latest_is_genesis_or_direct j hj with hgen | hdir
                  · exact Or.inl hgen
                  · exact Or.inr (Finset.mem_insert_of_mem hdir)
              · rw [Function.update_of_ne hji]
                exact ih.latest_is_genesis_or_direct j hj
            committed_eq_ancestors_latest := fun j hj => by
              dsimp only
              by_cases hji : j = i
              · subst hji
                rw [Function.update_self]
                simp only [applyDirectCommit_committed, applyDirectCommit_latestCommitted,
                  applyQC_committed, applyQC_latestCommitted,
                  ih.committed_eq_ancestors_latest j hj]
                split_ifs with hlt
                · have hanc : IsAncestor (st.validators j).latestCommitted qc₁.block := by
                    rcases hcomp with h | h
                    · exact h
                    · have := h.height_le; omega
                  exact Finset.union_eq_right.mpr hanc.ancestors_subset
                · have hanc : IsAncestor qc₁.block (st.validators j).latestCommitted := by
                    rcases hcomp with h | h
                    · have := h.height_le
                      have heq : (st.validators j).latestCommitted = qc₁.block :=
                        h.eq_of_height_eq (by omega)
                      rw [heq]; exact IsAncestor.refl _
                    · exact h
                  exact Finset.union_eq_left.mpr hanc.ancestors_subset
              · rw [Function.update_of_ne hji]
                exact ih.committed_eq_ancestors_latest j hj }
      · exact ih
    | byzSend m =>
      rw [moonshotStep_byzSend]
      split_ifs
      · exact { latest_is_genesis_or_direct := ih.latest_is_genesis_or_direct
                committed_eq_ancestors_latest := ih.committed_eq_ancestors_latest }
      · exact ih

/-- Isolate `all_ancestors_committed` (`arXiv:2403.16637`, Section 4.3 item 2, line 350): if an
honest validator commits a block `b`, it also commits every ancestor `a` of `b`. -/
theorem all_ancestors_committed (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {i : P} (hi : i ∉ F) {a b : Block Payload}
    (hb : b ∈ (st.validators i).committed) (hab : IsAncestor a b) :
    a ∈ (st.validators i).committed := by
  have hcinv := hst.commitInvariant hqi
  rw [hcinv.committed_eq_ancestors_latest i hi, mem_ancestors_iff] at hb ⊢
  exact hab.trans hb

/-- Isolate `committed_blocks_ancestors` (`arXiv:2403.16637`, Section 4.3 item 3, line 351): for
any two blocks committed by an honest validator, one is an ancestor of the other. -/
theorem committed_blocks_ancestors (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {i : P} (hi : i ∉ F) {b₁ b₂ : Block Payload}
    (h₁ : b₁ ∈ (st.validators i).committed) (h₂ : b₂ ∈ (st.validators i).committed) :
    IsAncestor b₁ b₂ ∨ IsAncestor b₂ b₁ := by
  have hcinv := hst.commitInvariant hqi
  rw [hcinv.committed_eq_ancestors_latest i hi, mem_ancestors_iff] at h₁ h₂
  exact isAncestor_or_of_common_descendant h₁ h₂

/-- Isolate `latest_committed_ancestors` (`arXiv:2403.16637`, Section 4.3 item 4, line 352): if
`B_i` and `B_j` are the latest blocks committed by honest validators `i` and `j`, then `B_i` is an
ancestor of `B_j` or vice versa. -/
theorem latest_committed_ancestors (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F) :
    IsAncestor (st.validators i).latestCommitted (st.validators j).latestCommitted ∨
      IsAncestor (st.validators j).latestCommitted (st.validators i).latestCommitted := by
  have hcinv := hst.commitInvariant hqi
  have hbinv := hst.baseInvariant
  rcases hcinv.latest_is_genesis_or_direct i hi with hgi | hdi
  · rw [hgi]; exact Or.inl (isAncestor_genesis _)
  · rcases hcinv.latest_is_genesis_or_direct j hj with hgj | hdj
    · rw [hgj]; exact Or.inr (isAncestor_genesis _)
    · obtain ⟨q₁, q₂, hq₁, hq₂, hqblk, hqvw, hqext⟩ := hbinv.directCommitted_spec i hi _ hdi
      obtain ⟨r₁, r₂, hr₁, hr₂, hrblk, hrvw, hrext⟩ := hbinv.directCommitted_spec j hj _ hdj
      rw [← hqblk, ← hrblk]
      exact directCommit_pair_comparable hqi hst hq₁ hq₂ hqvw hqext hr₁ hr₂ hrvw hrext

/-- Auxiliary derivation of `BlockchainPrefix st i j` from `IsAncestor latest_i latest_j` using
items 2 and 3 of Section 4.3 (`all_ancestors_committed` and `committed_blocks_ancestors`). -/
private lemma blockchainPrefix_of_latest_ancestor (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F)
    (hanc : IsAncestor (st.validators i).latestCommitted (st.validators j).latestCommitted) :
    BlockchainPrefix st i j := by
  have hcinv := hst.commitInvariant hqi
  refine ⟨hanc, ?_, ?_⟩
  · rw [hcinv.committed_eq_ancestors_latest i hi, hcinv.committed_eq_ancestors_latest j hj]
    exact hanc.ancestors_subset
  · intro b hbj hbni
    have hli_in_j : (st.validators i).latestCommitted ∈ (st.validators j).committed := by
      rw [hcinv.committed_eq_ancestors_latest j hj, mem_ancestors_iff]
      exact hanc
    rcases committed_blocks_ancestors hqi hst hj hbj hli_in_j with hbl | hlb
    · have hli_in_i : (st.validators i).latestCommitted ∈ (st.validators i).committed := by
        rw [hcinv.committed_eq_ancestors_latest i hi, mem_ancestors_iff]
        exact IsAncestor.refl _
      exact absurd (all_ancestors_committed hqi hst hi hli_in_i hbl) hbni
    · exact hlb

/-- Isolate `full_safety` (`arXiv:2403.16637`, Section 4.2 lines 314–315 & Section 4.3 item 5):
for every reachable state under quorum intersection and any two honest validators `i, j ∉ F`,
either `BlockchainPrefix st i j` or `BlockchainPrefix st j i`. -/
theorem full_safety (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F) :
    BlockchainPrefix st i j ∨ BlockchainPrefix st j i := by
  rcases latest_committed_ancestors hqi hst hi hj with hij | hji
  · exact Or.inl (blockchainPrefix_of_latest_ancestor hqi hst hi hj hij)
  · exact Or.inr (blockchainPrefix_of_latest_ancestor hqi hst hj hi hji)

/-- Main Safety Theorem of Pipelined Moonshot (`arXiv:2403.16637`, Section 3 *Safety*,
lines 253–257): in every reachable state under quorum intersection, for any two honest validators
`i, j ∉ F`, one validator's committed blockchain is a (not necessarily strict) prefix of the
other's. -/
theorem pipelinedMoonshot_safety (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F) :
    localBlockchain st i <+: localBlockchain st j ∨
      localBlockchain st j <+: localBlockchain st i := by
  simp only [localBlockchain_eq, ← isAncestor_iff_chain_isPrefix]
  exact latest_committed_ancestors hqi hst hi hj

/-- Deterministic SMR State Agreement (`arXiv:2403.16637`, Section 1 & Section 3): for any two
honest validators `i, j ∉ F` in a reachable state under quorum intersection, after executing the
prefix of length `min (localBlockchain st i).length (localBlockchain st j).length`, both reach
identical SMR states. -/
theorem pipelinedMoonshot_smr_agreement (hqi : HasQuorumIntersection qs F)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F) {S : Type*} (smInit : S) (smStep : S → Payload → S) :
    let k := min (localBlockchain st i).length (localBlockchain st j).length
    executeBlockchain smInit smStep ((localBlockchain st i).take k) =
      executeBlockchain smInit smStep ((localBlockchain st j).take k) := by
  intro k
  rcases pipelinedMoonshot_safety hqi hst hi hj with hpre | hpre
  · obtain ⟨t, ht⟩ := hpre
    have hk : k = (localBlockchain st i).length := by
      simp [k, ← ht]
    rw [hk, List.take_length, ← ht, List.take_left]
  · obtain ⟨t, ht⟩ := hpre
    have hk : k = (localBlockchain st j).length := by
      simp [k, ← ht]
    rw [hk, List.take_length, ← ht, List.take_left]

/-- Safety of Pipelined Moonshot over any `f`-threshold dissemination quorum system from
`CslibFrontier` (`F.card ≤ f`). -/
theorem pipelinedMoonshot_safety_of_thresholdDissemination
    (hqs : qs.IsThresholdDisseminationQuorumSystem f) (hF : F.card ≤ f)
    {st : MoonshotState P Payload} (hst : MoonshotReachable qs leader f F st)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F) :
    (BlockchainPrefix st i j ∨ BlockchainPrefix st j i) ∧
      (localBlockchain st i <+: localBlockchain st j ∨
        localBlockchain st j <+: localBlockchain st i) := by
  have hqi := hasQuorumIntersection_of_thresholdDissemination hqs hF
  exact ⟨full_safety hqi hst hi hj, pipelinedMoonshot_safety hqi hst hi hj⟩

/-- Main Byzantine-Threshold Safety Theorem (`arXiv:2403.16637`, Abstract line 107 & Section 3
line 179): for every finite network size `|P|` with fewer than one-third Byzantine validators
(`3 * f < Fintype.card P`, `F.card ≤ f`) and quorum threshold `|P| - f` (which equals `2 * f + 1`
when `|P| = 3 * f + 1`), Pipelined Moonshot allows no forks — for any two honest validators, one's
committed blockchain is a prefix of the other's (both in IVy's `BlockchainPrefix` sense and as
ordered block lists). -/
theorem pipelinedMoonshot_safety_byzantine_threshold [Fintype P]
    (hn : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {st : MoonshotState P Payload}
    (hst : MoonshotReachable (thresholdQuorums P (Fintype.card P - f)) leader f F st)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F) :
    (BlockchainPrefix st i j ∨ BlockchainPrefix st j i) ∧
      (localBlockchain st i <+: localBlockchain st j ∨
        localBlockchain st j <+: localBlockchain st i) :=
  pipelinedMoonshot_safety_of_thresholdDissemination
    (isThresholdDisseminationQuorumSystem_thresholdQuorums_sub hn) hF hst hi hj

/-- Exact `n = 3 * f + 1`, quorum size `2 * f + 1` specialization (`arXiv:2403.16637`, Section 3
line 179). -/
theorem pipelinedMoonshot_safety_three_f_plus_one [Fintype P]
    (hn : Fintype.card P = 3 * f + 1) (hF : F.card ≤ f)
    {st : MoonshotState P Payload}
    (hst : MoonshotReachable (thresholdQuorums P (2 * f + 1)) leader f F st)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F) :
    (BlockchainPrefix st i j ∨ BlockchainPrefix st j i) ∧
      (localBlockchain st i <+: localBlockchain st j ∨
        localBlockchain st j <+: localBlockchain st i) := by
  have hqi := hasQuorumIntersection_three_f_plus_one hn hF
  exact ⟨full_safety hqi hst hi hj, pipelinedMoonshot_safety hqi hst hi hj⟩

end SafetyProofs

end Papers.arxiv_2403_16637
