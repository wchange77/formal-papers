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

public import Papers.arxiv_2403_16637.Protocol

/-!
# Base Inductive Invariants of Pipelined Moonshot

This module establishes the foundational inductive invariants (`BaseInvariant`) satisfied by every
reachable configuration of the Pipelined Moonshot transition system (`MoonshotReachable`) without
assuming quorum intersection. These invariants capture per-validator view/lock ordering, vote
uniqueness and cross-type consistency across optimistic, normal, and fallback votes, timeout
watermarks, cross-view vote-to-timeout lock persistence, and direct-commit witnesses
(`arXiv:2403.16637`, Sections 3 and 4.2–4.3).

## Main definitions

* `Papers.arxiv_2403_16637.BaseInvariant`: conjunction of operational invariants preserved by
  every `moonshotStep` transition.

## Main results

* `Papers.arxiv_2403_16637.MoonshotReachable.baseInvariant`: every reachable Pipelined Moonshot
  state satisfies `BaseInvariant`.
-/

public section

namespace Papers.arxiv_2403_16637

open Cslib.Distributed.ByzantineQuorum

/-! ### Base inductive protocol invariants -/

/-- Inductive protocol invariants satisfied by every reachable Pipelined Moonshot configuration
without requiring quorum intersection. -/
structure BaseInvariant {P Payload : Type*} [DecidableEq P]
    (qs : QuorumSystem P) (F : Finset P) (st : MoonshotState P Payload) : Prop where
  /-- Every honest validator has current view at least `1`. -/
  view_pos : ∀ i, i ∉ F → 1 ≤ (st.validators i).view
  /-- Every honest validator's lock has view strictly less than its current view. -/
  lock_lt_view : ∀ i, i ∉ F → (st.validators i).lock.view < (st.validators i).view
  /-- Every honest validator's lock is a valid QC on the current network. -/
  lock_valid : ∀ i, i ∉ F → (st.validators i).lock.ValidIn qs st.network
  /-- Honest optimistic vote view watermark never exceeds current view. -/
  optVoteView_le_view : ∀ i, i ∉ F → (st.validators i).optVoteView ≤ (st.validators i).view
  /-- Honest normal vote view watermark never exceeds current view. -/
  normalVoteView_le_view : ∀ i, i ∉ F → (st.validators i).normalVoteView ≤ (st.validators i).view
  /-- Honest fallback vote view watermark never exceeds current view. -/
  fallbackVoteView_le_view :
    ∀ i, i ∉ F → (st.validators i).fallbackVoteView ≤ (st.validators i).view
  /-- Every honest timeout message on the network has view `≤` the sender's `timeoutView`. -/
  honest_timeout_le : ∀ tm, MoonshotMsg.timeout tm ∈ st.network → tm.sender ∉ F →
    tm.view ≤ (st.validators tm.sender).timeoutView
  /-- Structural invariants of every honest optimistic vote on the network. -/
  honest_vote_opt : ∀ v b i, MoonshotMsg.vote .opt v b i ∈ st.network → i ∉ F →
    0 < v ∧ b.view = v ∧
      v ≤ (st.validators i).view ∧
      v ≤ (st.validators i).optVoteView ∧
      ((st.validators i).optVoteView = v → (st.validators i).optVoteBlock = b) ∧
      (∃ qc_p : QuorumCert P Payload,
        qc_p.ValidIn qs st.network ∧ qc_p.view + 1 = v ∧ DirectlyExtends b qc_p.block) ∧
      (∀ tm : TimeoutMsg P Payload,
        MoonshotMsg.timeout tm ∈ st.network → tm.sender = i → tm.view + 1 ≠ v)
  /-- Honest optimistic votes are unique per `(validator, view)`. -/
  honest_vote_opt_unique : ∀ v b₁ b₂ i,
    MoonshotMsg.vote .opt v b₁ i ∈ st.network →
    MoonshotMsg.vote .opt v b₂ i ∈ st.network → i ∉ F → b₁ = b₂
  /-- An honest validator's optimistic vote and normal vote in the same view match. -/
  honest_vote_opt_normal_eq : ∀ v b₁ b₂ i,
    MoonshotMsg.vote .opt v b₁ i ∈ st.network →
    MoonshotMsg.vote .normal v b₂ i ∈ st.network → i ∉ F → b₁ = b₂
  /-- Structural invariants of every honest normal vote on the network. -/
  honest_vote_normal : ∀ v b i, MoonshotMsg.vote .normal v b i ∈ st.network → i ∉ F →
    0 < v ∧ b.view = v ∧
      v ≤ (st.validators i).view ∧
      v ≤ (st.validators i).normalVoteView ∧
      ∃ qc_p : QuorumCert P Payload,
        qc_p.ValidIn qs st.network ∧ qc_p.view + 1 = v ∧ DirectlyExtends b qc_p.block
  /-- Honest normal votes are unique per `(validator, view)`. -/
  honest_vote_normal_unique : ∀ v b₁ b₂ i,
    MoonshotMsg.vote .normal v b₁ i ∈ st.network →
    MoonshotMsg.vote .normal v b₂ i ∈ st.network → i ∉ F → b₁ = b₂
  /-- No honest validator sends both a normal vote and a fallback vote in the same view. -/
  honest_vote_normal_not_fallback : ∀ v b₁ b₂ i,
    MoonshotMsg.vote .normal v b₁ i ∈ st.network →
    MoonshotMsg.vote .fallback v b₂ i ∈ st.network → i ∉ F → False
  /-- Structural invariants of every honest fallback vote on the network. -/
  honest_vote_fallback : ∀ v b i, MoonshotMsg.vote .fallback v b i ∈ st.network → i ∉ F →
    0 < v ∧ b.view = v ∧
      v ≤ (st.validators i).view ∧
      v ≤ (st.validators i).fallbackVoteView ∧
      ∃ (highQC : QuorumCert P Payload) (tc : TimeoutCert P Payload),
        tc.ValidIn qs st.network ∧ tc.view + 1 = v ∧ HighestQC tc highQC ∧
        DirectlyExtends b highQC.block
  /-- Honest fallback votes are unique per `(validator, view)`. -/
  honest_vote_fallback_unique : ∀ v b₁ b₂ i,
    MoonshotMsg.vote .fallback v b₁ i ∈ st.network →
    MoonshotMsg.vote .fallback v b₂ i ∈ st.network → i ∉ F → b₁ = b₂
  /-- After voting for `b` extending `bp`, an honest validator's lock view is always `≥ bp.view`. -/
  honest_vote_parent_le_lock : ∀ k v b i bp,
    MoonshotMsg.vote k v b i ∈ st.network → i ∉ F → DirectlyExtends b bp →
    bp.view ≤ (st.validators i).lock.view
  /-- Cross-view lock persistence: if honest `i` votes for `b` (extending `bp`) in view `v` and
  sends timeout `tm` for view `tm.view ≥ v`, then `bp.view ≤ tm.lock.view`. -/
  honest_vote_timeout_lock : ∀ k v b i bp tm,
    MoonshotMsg.vote k v b i ∈ st.network → i ∉ F → DirectlyExtends b bp →
    MoonshotMsg.timeout tm ∈ st.network → tm.sender = i → v ≤ tm.view →
    bp.view ≤ tm.lock.view
  /-- Every directly committed block of an honest validator is witnessed by valid adjacent QCs. -/
  directCommitted_spec : ∀ i, i ∉ F → ∀ b ∈ (st.validators i).directCommitted,
    ∃ qc₁ qc₂ : QuorumCert P Payload,
      qc₁.ValidIn qs st.network ∧ qc₂.ValidIn qs st.network ∧
      qc₁.block = b ∧ qc₁.view + 1 = qc₂.view ∧ DirectlyExtends qc₂.block qc₁.block

section BaseInvariantProofs

variable {P Payload : Type*} [DecidableEq P]
  {qs : QuorumSystem P} {leader : ℕ → P} {f : ℕ} {F : Finset P}

/-- Pointwise lifting of a per-validator property across `Function.update`. -/
private lemma forall_update (Q : P → ValidatorState P Payload → Prop)
    {g : P → ValidatorState P Payload} {i : P} {a : ValidatorState P Payload}
    (hi : Q i a) (ho : ∀ j, Q j (g j)) (j : P) : Q j (Function.update g i a j) := by
  by_cases hji : j = i
  · subst hji; rw [Function.update_self]; exact hi
  · rw [Function.update_of_ne hji]; exact ho j

/-- Pointwise lifting of an honest-validator property across `Function.update`. -/
private lemma forall_update_honest (Q : ValidatorState P Payload → Prop)
    {g : P → ValidatorState P Payload} {i : P} {a : ValidatorState P Payload}
    (hi : i ∉ F → Q a) (ho : ∀ j, j ∉ F → Q (g j)) :
    ∀ j, j ∉ F → Q (Function.update g i a j) :=
  forall_update (fun j rv => j ∉ F → Q rv) hi ho

private lemma baseInvariant_init :
    BaseInvariant qs F (initMoonshotState P Payload) := by
  refine
    { view_pos := fun _ _ => le_rfl
      lock_lt_view := fun _ _ => by simp
      lock_valid := fun _ _ => trivial
      optVoteView_le_view := fun _ _ => by simp
      normalVoteView_le_view := fun _ _ => by simp
      fallbackVoteView_le_view := fun _ _ => by simp
      honest_timeout_le := fun _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_opt := fun _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_opt_unique := fun _ _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_opt_normal_eq := fun _ _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_normal := fun _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_normal_unique := fun _ _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_normal_not_fallback := fun _ _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_fallback := fun _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_fallback_unique := fun _ _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_parent_le_lock := fun _ _ _ _ _ hm => absurd hm (Finset.notMem_empty _)
      honest_vote_timeout_lock := fun _ _ _ _ _ _ hm => absurd hm (Finset.notMem_empty _)
      directCommitted_spec := fun _ _ _ hb => absurd hb (Finset.notMem_empty _) }

/-- Growing the network without adding honest votes or honest timeouts preserves
`BaseInvariant`. -/
private lemma BaseInvariant.mono_net_no_honest {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {net' : Finset (MoonshotMsg P Payload)}
    (hsub : st.network ⊆ net')
    (hvote : ∀ k v b i, i ∉ F →
      MoonshotMsg.vote k v b i ∈ net' → MoonshotMsg.vote k v b i ∈ st.network)
    (htimeout : ∀ tm, tm.sender ∉ F →
      MoonshotMsg.timeout tm ∈ net' → MoonshotMsg.timeout tm ∈ st.network) :
    BaseInvariant qs F { st with network := net' } := by
  refine
    { view_pos := inv.view_pos
      lock_lt_view := inv.lock_lt_view
      lock_valid := fun i hi => (inv.lock_valid i hi).mono hsub
      optVoteView_le_view := inv.optVoteView_le_view
      normalVoteView_le_view := inv.normalVoteView_le_view
      fallbackVoteView_le_view := inv.fallbackVoteView_le_view
      honest_timeout_le := fun tm hm htmF => inv.honest_timeout_le tm (htimeout tm htmF hm) htmF
      honest_vote_opt := fun v b i hm hi => by
        obtain ⟨hpos, hbv, hv, hov, hob, ⟨qcp, hqcp, hqv, hext⟩, hntm⟩ :=
          inv.honest_vote_opt v b i (hvote .opt v b i hi hm) hi
        exact ⟨hpos, hbv, hv, hov, hob, ⟨qcp, hqcp.mono hsub, hqv, hext⟩,
          fun tm htm hsend => hntm tm (htimeout tm (hsend.symm ▸ hi) htm) hsend⟩
      honest_vote_opt_unique := fun v b₁ b₂ i h₁ h₂ hi =>
        inv.honest_vote_opt_unique v b₁ b₂ i
          (hvote .opt v b₁ i hi h₁) (hvote .opt v b₂ i hi h₂) hi
      honest_vote_opt_normal_eq := fun v b₁ b₂ i h₁ h₂ hi =>
        inv.honest_vote_opt_normal_eq v b₁ b₂ i
          (hvote .opt v b₁ i hi h₁) (hvote .normal v b₂ i hi h₂) hi
      honest_vote_normal := fun v b i hm hi => by
        obtain ⟨hpos, hbv, hv, hnv, ⟨qcp, hqcp, hqv, hext⟩⟩ :=
          inv.honest_vote_normal v b i (hvote .normal v b i hi hm) hi
        exact ⟨hpos, hbv, hv, hnv, ⟨qcp, hqcp.mono hsub, hqv, hext⟩⟩
      honest_vote_normal_unique := fun v b₁ b₂ i h₁ h₂ hi =>
        inv.honest_vote_normal_unique v b₁ b₂ i
          (hvote .normal v b₁ i hi h₁) (hvote .normal v b₂ i hi h₂) hi
      honest_vote_normal_not_fallback := fun v b₁ b₂ i h₁ h₂ hi =>
        inv.honest_vote_normal_not_fallback v b₁ b₂ i
          (hvote .normal v b₁ i hi h₁) (hvote .fallback v b₂ i hi h₂) hi
      honest_vote_fallback := fun v b i hm hi => by
        obtain ⟨hpos, hbv, hv, hfv, ⟨hqc, tc, htc, htcv, hhi, hext⟩⟩ :=
          inv.honest_vote_fallback v b i (hvote .fallback v b i hi hm) hi
        exact ⟨hpos, hbv, hv, hfv, ⟨hqc, tc, htc.mono hsub, htcv, hhi, hext⟩⟩
      honest_vote_fallback_unique := fun v b₁ b₂ i h₁ h₂ hi =>
        inv.honest_vote_fallback_unique v b₁ b₂ i
          (hvote .fallback v b₁ i hi h₁) (hvote .fallback v b₂ i hi h₂) hi
      honest_vote_parent_le_lock := fun k v b i bp hm hi hext =>
        inv.honest_vote_parent_le_lock k v b i bp (hvote k v b i hi hm) hi hext
      honest_vote_timeout_lock := fun k v b i bp tm hm hi hext htm hsend hle =>
        inv.honest_vote_timeout_lock k v b i bp tm (hvote k v b i hi hm) hi hext
          (htimeout tm (hsend.symm ▸ hi) htm) hsend hle
      directCommitted_spec := fun i hi b hb => by
        obtain ⟨qc₁, qc₂, h₁, h₂, hblk, hvw, hext⟩ := inv.directCommitted_spec i hi b hb
        exact ⟨qc₁, qc₂, h₁.mono hsub, h₂.mono hsub, hblk, hvw, hext⟩ }

/-- Generic preservation of `BaseInvariant` when updating only validator `i`'s local state
without modifying the network or any vote watermarks. -/
private lemma BaseInvariant.update_validator {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {i : P} (r' : ValidatorState P Payload)
    (hview : (st.validators i).view ≤ r'.view)
    (hlock_lt : i ∉ F → r'.lock.view < r'.view)
    (hlock_val : i ∉ F → r'.lock.ValidIn qs st.network)
    (hlock_ge : (st.validators i).lock.view ≤ r'.lock.view)
    (hto_ge : (st.validators i).timeoutView ≤ r'.timeoutView)
    (hov : r'.optVoteView = (st.validators i).optVoteView)
    (hob : r'.optVoteBlock = (st.validators i).optVoteBlock)
    (hnv : r'.normalVoteView = (st.validators i).normalVoteView)
    (hfv : r'.fallbackVoteView = (st.validators i).fallbackVoteView)
    (hdir : i ∉ F → ∀ b ∈ r'.directCommitted,
      ∃ qc₁ qc₂ : QuorumCert P Payload,
        qc₁.ValidIn qs st.network ∧ qc₂.ValidIn qs st.network ∧
        qc₁.block = b ∧ qc₁.view + 1 = qc₂.view ∧ DirectlyExtends qc₂.block qc₁.block) :
    BaseInvariant qs F { st with validators := Function.update st.validators i r' } :=
  { view_pos :=
      forall_update_honest (fun rv => 1 ≤ rv.view)
        (fun hi => (inv.view_pos i hi).trans hview) inv.view_pos
    lock_lt_view :=
      forall_update_honest (fun rv => rv.lock.view < rv.view) hlock_lt inv.lock_lt_view
    lock_valid :=
      forall_update_honest (fun rv => rv.lock.ValidIn qs st.network) hlock_val inv.lock_valid
    optVoteView_le_view :=
      forall_update_honest (fun rv => rv.optVoteView ≤ rv.view)
        (fun hi => hov ▸ (inv.optVoteView_le_view i hi).trans hview) inv.optVoteView_le_view
    normalVoteView_le_view :=
      forall_update_honest (fun rv => rv.normalVoteView ≤ rv.view)
        (fun hi => hnv ▸ (inv.normalVoteView_le_view i hi).trans hview) inv.normalVoteView_le_view
    fallbackVoteView_le_view :=
      forall_update_honest (fun rv => rv.fallbackVoteView ≤ rv.view)
        (fun hi => hfv ▸ (inv.fallbackVoteView_le_view i hi).trans hview)
        inv.fallbackVoteView_le_view
    honest_timeout_le := fun tm hm htmF =>
      forall_update (fun j r => tm.sender = j → tm.view ≤ r.timeoutView)
        (fun hji => (hji ▸ inv.honest_timeout_le tm hm htmF).trans hto_ge)
        (fun _ hji => hji ▸ inv.honest_timeout_le tm hm htmF) tm.sender rfl
    honest_vote_opt := fun v b j hm hj =>
      forall_update
        (fun j r => MoonshotMsg.vote .opt v b j ∈ st.network → j ∉ F →
          0 < v ∧ b.view = v ∧ v ≤ r.view ∧ v ≤ r.optVoteView ∧
            (r.optVoteView = v → r.optVoteBlock = b) ∧
            (∃ qc_p : QuorumCert P Payload,
              qc_p.ValidIn qs st.network ∧ qc_p.view + 1 = v ∧ DirectlyExtends b qc_p.block) ∧
            (∀ tm : TimeoutMsg P Payload,
              MoonshotMsg.timeout tm ∈ st.network → tm.sender = j → tm.view + 1 ≠ v))
        (fun hm' hi => by
          obtain ⟨hpos, hbv, hv, hov', hob', hqcp, hntm⟩ := inv.honest_vote_opt v b i hm' hi
          rw [hov, hob]
          exact ⟨hpos, hbv, hv.trans hview, hov', hob', hqcp, hntm⟩)
        (fun j => inv.honest_vote_opt v b j) j hm hj
    honest_vote_opt_unique := inv.honest_vote_opt_unique
    honest_vote_opt_normal_eq := inv.honest_vote_opt_normal_eq
    honest_vote_normal := fun v b j hm hj =>
      forall_update
        (fun j r => MoonshotMsg.vote .normal v b j ∈ st.network → j ∉ F →
          0 < v ∧ b.view = v ∧ v ≤ r.view ∧ v ≤ r.normalVoteView ∧
            ∃ qc_p : QuorumCert P Payload,
              qc_p.ValidIn qs st.network ∧ qc_p.view + 1 = v ∧ DirectlyExtends b qc_p.block)
        (fun hm' hi => by
          obtain ⟨hpos, hbv, hv, hnv', hqcp⟩ := inv.honest_vote_normal v b i hm' hi
          rw [hnv]
          exact ⟨hpos, hbv, hv.trans hview, hnv', hqcp⟩)
        (fun j => inv.honest_vote_normal v b j) j hm hj
    honest_vote_normal_unique := inv.honest_vote_normal_unique
    honest_vote_normal_not_fallback := inv.honest_vote_normal_not_fallback
    honest_vote_fallback := fun v b j hm hj =>
      forall_update
        (fun j r => MoonshotMsg.vote .fallback v b j ∈ st.network → j ∉ F →
          0 < v ∧ b.view = v ∧ v ≤ r.view ∧ v ≤ r.fallbackVoteView ∧
            ∃ (highQC : QuorumCert P Payload) (tc : TimeoutCert P Payload),
              tc.ValidIn qs st.network ∧ tc.view + 1 = v ∧ HighestQC tc highQC ∧
              DirectlyExtends b highQC.block)
        (fun hm' hi => by
          obtain ⟨hpos, hbv, hv, hfv', htc⟩ := inv.honest_vote_fallback v b i hm' hi
          rw [hfv]
          exact ⟨hpos, hbv, hv.trans hview, hfv', htc⟩)
        (fun j => inv.honest_vote_fallback v b j) j hm hj
    honest_vote_fallback_unique := inv.honest_vote_fallback_unique
    honest_vote_parent_le_lock := fun k v b j bp hm hj hext =>
      forall_update
        (fun j r => MoonshotMsg.vote k v b j ∈ st.network → j ∉ F →
          bp.view ≤ r.lock.view)
        (fun hm' hi => (inv.honest_vote_parent_le_lock k v b i bp hm' hi hext).trans hlock_ge)
        (fun j hm' hj' => inv.honest_vote_parent_le_lock k v b j bp hm' hj' hext) j hm hj
    honest_vote_timeout_lock := inv.honest_vote_timeout_lock
    directCommitted_spec :=
      forall_update_honest (fun rv => ∀ b ∈ rv.directCommitted,
        ∃ qc₁ qc₂ : QuorumCert P Payload,
          qc₁.ValidIn qs st.network ∧ qc₂.ValidIn qs st.network ∧
          qc₁.block = b ∧ qc₁.view + 1 = qc₂.view ∧ DirectlyExtends qc₂.block qc₁.block)
        hdir inv.directCommitted_spec }

/-- Updating validator `i` via `applyQC` with a valid QC preserves `BaseInvariant`. -/
private lemma BaseInvariant.step_applyQC {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {i : P} {qc : QuorumCert P Payload}
    (hqc : qc.ValidIn qs st.network) :
    BaseInvariant qs F
      { st with validators := Function.update st.validators i (applyQC (st.validators i) qc) } :=
  inv.update_validator (i := i) (applyQC (st.validators i) qc)
    (applyQC_view_ge _ _)
    (fun hi => applyQC_lock_lt_view (inv.lock_lt_view i hi))
    (fun hi => applyQC_lock_valid (inv.lock_valid i hi) hqc)
    (applyQC_lock_view_ge _ _)
    (le_of_eq (applyQC_timeoutView _ _).symm)
    (applyQC_optVoteView _ _) (applyQC_optVoteBlock _ _)
    (applyQC_normalVoteView _ _) (applyQC_fallbackVoteView _ _)
    (fun hi b hb => by rw [applyQC_directCommitted] at hb; exact inv.directCommitted_spec i hi b hb)

/-- Updating validator `i` via `applyTC` preserves `BaseInvariant`. -/
private lemma BaseInvariant.step_applyTC {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {i : P} (tc : TimeoutCert P Payload) :
    BaseInvariant qs F
      { st with validators := Function.update st.validators i (applyTC (st.validators i) tc) } :=
  inv.update_validator (i := i) (applyTC (st.validators i) tc)
    (applyTC_view_ge _ _)
    (fun hi => by
      rw [applyTC_lock]; exact lt_of_lt_of_le (inv.lock_lt_view i hi) (applyTC_view_ge _ _))
    (fun hi => by rw [applyTC_lock]; exact inv.lock_valid i hi)
    (by rw [applyTC_lock])
    (le_of_eq (applyTC_timeoutView _ _).symm)
    (applyTC_optVoteView _ _) (applyTC_optVoteBlock _ _)
    (applyTC_normalVoteView _ _) (applyTC_fallbackVoteView _ _)
    (fun hi b hb => by rw [applyTC_directCommitted] at hb; exact inv.directCommitted_spec i hi b hb)

/-- Helper to lift `directCommitted_spec` when validator `i`'s `directCommitted` is unchanged
and the network grows along `hsub`. -/
private lemma directCommitted_spec_mono_update {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {net' : Finset (MoonshotMsg P Payload)} (hsub : st.network ⊆ net')
    {i : P} {r' : ValidatorState P Payload}
    (hdir : r'.directCommitted = (st.validators i).directCommitted) :
    ∀ j, j ∉ F → ∀ b ∈ (Function.update st.validators i r' j).directCommitted,
      ∃ qc₁ qc₂ : QuorumCert P Payload,
        qc₁.ValidIn qs net' ∧ qc₂.ValidIn qs net' ∧
        qc₁.block = b ∧ qc₁.view + 1 = qc₂.view ∧ DirectlyExtends qc₂.block qc₁.block :=
  forall_update_honest
    (fun r => ∀ b ∈ r.directCommitted,
      ∃ qc₁ qc₂ : QuorumCert P Payload,
        qc₁.ValidIn qs net' ∧ qc₂.ValidIn qs net' ∧
        qc₁.block = b ∧ qc₁.view + 1 = qc₂.view ∧ DirectlyExtends qc₂.block qc₁.block)
    (fun hi b hb => by
      rw [hdir] at hb
      obtain ⟨qc₁, qc₂, h₁, h₂, hblk, hvw, hext⟩ := inv.directCommitted_spec i hi b hb
      exact ⟨qc₁, qc₂, h₁.mono hsub, h₂.mono hsub, hblk, hvw, hext⟩)
    (fun j hj b hb => by
      obtain ⟨qc₁, qc₂, h₁, h₂, hblk, hvw, hext⟩ := inv.directCommitted_spec j hj b hb
      exact ⟨qc₁, qc₂, h₁.mono hsub, h₂.mono hsub, hblk, hvw, hext⟩)

/-- Helper to construct `BaseInvariant` for a step that grows the network along `hsub` while
preserving validator `i`'s `view`, `lock`, and `directCommitted`. -/
private lemma BaseInvariant.mk_same_view_lock {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {net' : Finset (MoonshotMsg P Payload)}
    (hsub : st.network ⊆ net') {i : P} {r' : ValidatorState P Payload}
    (hview : r'.view = (st.validators i).view)
    (hlock : r'.lock = (st.validators i).lock)
    (hdir : r'.directCommitted = (st.validators i).directCommitted)
    (hopt_le : i ∉ F → r'.optVoteView ≤ r'.view)
    (hnorm_le : i ∉ F → r'.normalVoteView ≤ r'.view)
    (hfb_le : i ∉ F → r'.fallbackVoteView ≤ r'.view)
    (hto_le : ∀ tm, MoonshotMsg.timeout tm ∈ net' → tm.sender ∉ F →
      tm.view ≤ (Function.update st.validators i r' tm.sender).timeoutView)
    (hopt : ∀ v b j, MoonshotMsg.vote .opt v b j ∈ net' → j ∉ F →
      0 < v ∧ b.view = v ∧
        v ≤ (Function.update st.validators i r' j).view ∧
        v ≤ (Function.update st.validators i r' j).optVoteView ∧
        ((Function.update st.validators i r' j).optVoteView = v →
          (Function.update st.validators i r' j).optVoteBlock = b) ∧
        (∃ qc_p : QuorumCert P Payload,
          qc_p.ValidIn qs net' ∧ qc_p.view + 1 = v ∧ DirectlyExtends b qc_p.block) ∧
        (∀ tm : TimeoutMsg P Payload,
          MoonshotMsg.timeout tm ∈ net' → tm.sender = j → tm.view + 1 ≠ v))
    (hopt_u : ∀ v b₁ b₂ j,
      MoonshotMsg.vote .opt v b₁ j ∈ net' → MoonshotMsg.vote .opt v b₂ j ∈ net' →
      j ∉ F → b₁ = b₂)
    (hopt_norm : ∀ v b₁ b₂ j,
      MoonshotMsg.vote .opt v b₁ j ∈ net' → MoonshotMsg.vote .normal v b₂ j ∈ net' →
      j ∉ F → b₁ = b₂)
    (hnorm : ∀ v b j, MoonshotMsg.vote .normal v b j ∈ net' → j ∉ F →
      0 < v ∧ b.view = v ∧
        v ≤ (Function.update st.validators i r' j).view ∧
        v ≤ (Function.update st.validators i r' j).normalVoteView ∧
        ∃ qc_p : QuorumCert P Payload,
          qc_p.ValidIn qs net' ∧ qc_p.view + 1 = v ∧ DirectlyExtends b qc_p.block)
    (hnorm_u : ∀ v b₁ b₂ j,
      MoonshotMsg.vote .normal v b₁ j ∈ net' → MoonshotMsg.vote .normal v b₂ j ∈ net' →
      j ∉ F → b₁ = b₂)
    (hnorm_fb : ∀ v b₁ b₂ j,
      MoonshotMsg.vote .normal v b₁ j ∈ net' → MoonshotMsg.vote .fallback v b₂ j ∈ net' →
      j ∉ F → False)
    (hfb : ∀ v b j, MoonshotMsg.vote .fallback v b j ∈ net' → j ∉ F →
      0 < v ∧ b.view = v ∧
        v ≤ (Function.update st.validators i r' j).view ∧
        v ≤ (Function.update st.validators i r' j).fallbackVoteView ∧
        ∃ (highQC : QuorumCert P Payload) (tc : TimeoutCert P Payload),
          tc.ValidIn qs net' ∧ tc.view + 1 = v ∧ HighestQC tc highQC ∧
          DirectlyExtends b highQC.block)
    (hfb_u : ∀ v b₁ b₂ j,
      MoonshotMsg.vote .fallback v b₁ j ∈ net' → MoonshotMsg.vote .fallback v b₂ j ∈ net' →
      j ∉ F → b₁ = b₂)
    (hparent : ∀ k v b j bp,
      MoonshotMsg.vote k v b j ∈ net' → j ∉ F → DirectlyExtends b bp →
      bp.view ≤ (Function.update st.validators i r' j).lock.view)
    (htlock : ∀ k v b j bp tm,
      MoonshotMsg.vote k v b j ∈ net' → j ∉ F → DirectlyExtends b bp →
      MoonshotMsg.timeout tm ∈ net' → tm.sender = j → v ≤ tm.view →
      bp.view ≤ tm.lock.view) :
    BaseInvariant qs F
      { network := net', validators := Function.update st.validators i r' } :=
  { view_pos :=
      forall_update_honest (fun rv => 1 ≤ rv.view)
        (fun hi => by rw [hview]; exact inv.view_pos i hi) inv.view_pos
    lock_lt_view :=
      forall_update_honest (fun rv => rv.lock.view < rv.view)
        (fun hi => by rw [hview, hlock]; exact inv.lock_lt_view i hi) inv.lock_lt_view
    lock_valid :=
      forall_update_honest (fun rv => rv.lock.ValidIn qs net')
        (fun hi => by rw [hlock]; exact (inv.lock_valid i hi).mono hsub)
        (fun j hj => (inv.lock_valid j hj).mono hsub)
    optVoteView_le_view :=
      forall_update_honest (fun rv => rv.optVoteView ≤ rv.view) hopt_le inv.optVoteView_le_view
    normalVoteView_le_view :=
      forall_update_honest (fun rv => rv.normalVoteView ≤ rv.view)
        hnorm_le inv.normalVoteView_le_view
    fallbackVoteView_le_view :=
      forall_update_honest (fun rv => rv.fallbackVoteView ≤ rv.view)
        hfb_le inv.fallbackVoteView_le_view
    honest_timeout_le := hto_le
    honest_vote_opt := hopt
    honest_vote_opt_unique := hopt_u
    honest_vote_opt_normal_eq := hopt_norm
    honest_vote_normal := hnorm
    honest_vote_normal_unique := hnorm_u
    honest_vote_normal_not_fallback := hnorm_fb
    honest_vote_fallback := hfb
    honest_vote_fallback_unique := hfb_u
    honest_vote_parent_le_lock := hparent
    honest_vote_timeout_lock := htlock
    directCommitted_spec := directCommitted_spec_mono_update inv hsub hdir }

/-- Lift `honest_timeout_le` when validator `i`'s `timeoutView` is unchanged and no new
timeouts appear in `net'`. -/
private lemma BaseInvariant.honest_timeout_le_same {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {net' : Finset (MoonshotMsg P Payload)}
    {i : P} {r' : ValidatorState P Payload}
    (hto : r'.timeoutView = (st.validators i).timeoutView)
    (htm : ∀ tm, MoonshotMsg.timeout tm ∈ net' → MoonshotMsg.timeout tm ∈ st.network) :
    ∀ tm, MoonshotMsg.timeout tm ∈ net' → tm.sender ∉ F →
      tm.view ≤ (Function.update st.validators i r' tm.sender).timeoutView := fun tm hm htmF => by
  have hm' := htm tm hm
  refine forall_update (fun j rv => tm.sender = j → tm.view ≤ rv.timeoutView)
    ?_ ?_ tm.sender rfl
  · intro hji; rw [hto, ← hji]; exact inv.honest_timeout_le tm hm' htmF
  · intro _ hji; rw [← hji]; exact inv.honest_timeout_le tm hm' htmF

/-- Lift `honest_vote_opt` when validator `i`'s `view`, `optVoteView`, and `optVoteBlock` are
unchanged and no new optimistic votes or timeouts appear in `net'`. -/
private lemma BaseInvariant.honest_vote_opt_same {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {net' : Finset (MoonshotMsg P Payload)}
    (hsub : st.network ⊆ net') {i : P} {r' : ValidatorState P Payload}
    (hview : r'.view = (st.validators i).view)
    (hov : r'.optVoteView = (st.validators i).optVoteView)
    (hob : r'.optVoteBlock = (st.validators i).optVoteBlock)
    (hopt : ∀ v b j, MoonshotMsg.vote .opt v b j ∈ net' → MoonshotMsg.vote .opt v b j ∈ st.network)
    (htm : ∀ tm, MoonshotMsg.timeout tm ∈ net' → MoonshotMsg.timeout tm ∈ st.network) :
    ∀ v b j, MoonshotMsg.vote .opt v b j ∈ net' → j ∉ F →
      0 < v ∧ b.view = v ∧
        v ≤ (Function.update st.validators i r' j).view ∧
        v ≤ (Function.update st.validators i r' j).optVoteView ∧
        ((Function.update st.validators i r' j).optVoteView = v →
          (Function.update st.validators i r' j).optVoteBlock = b) ∧
        (∃ qc_p : QuorumCert P Payload,
          qc_p.ValidIn qs net' ∧ qc_p.view + 1 = v ∧ DirectlyExtends b qc_p.block) ∧
        (∀ tm : TimeoutMsg P Payload,
          MoonshotMsg.timeout tm ∈ net' → tm.sender = j → tm.view + 1 ≠ v) :=
  fun v b j hm hj => by
    obtain ⟨hpos, hbv, hv, hov', hob', ⟨qcp, hqcp, hqv, hext⟩, hntm⟩ :=
      inv.honest_vote_opt v b j (hopt v b j hm) hj
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, hview, hov, hob]
      exact ⟨hpos, hbv, hv, hov', hob', ⟨qcp, hqcp.mono hsub, hqv, hext⟩,
        fun tm hm' hsend => hntm tm (htm tm hm') hsend⟩
    · rw [Function.update_of_ne hji]
      exact ⟨hpos, hbv, hv, hov', hob', ⟨qcp, hqcp.mono hsub, hqv, hext⟩,
        fun tm hm' hsend => hntm tm (htm tm hm') hsend⟩

/-- Lift `honest_vote_normal` when validator `i`'s `view` and `normalVoteView` are unchanged
and no new normal votes appear in `net'`. -/
private lemma BaseInvariant.honest_vote_normal_same {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {net' : Finset (MoonshotMsg P Payload)}
    (hsub : st.network ⊆ net') {i : P} {r' : ValidatorState P Payload}
    (hview : r'.view = (st.validators i).view)
    (hnv : r'.normalVoteView = (st.validators i).normalVoteView)
    (hnorm : ∀ v b j,
      MoonshotMsg.vote .normal v b j ∈ net' → MoonshotMsg.vote .normal v b j ∈ st.network) :
    ∀ v b j, MoonshotMsg.vote .normal v b j ∈ net' → j ∉ F →
      0 < v ∧ b.view = v ∧
        v ≤ (Function.update st.validators i r' j).view ∧
        v ≤ (Function.update st.validators i r' j).normalVoteView ∧
        ∃ qc_p : QuorumCert P Payload,
          qc_p.ValidIn qs net' ∧ qc_p.view + 1 = v ∧ DirectlyExtends b qc_p.block :=
  fun v b j hm hj => by
    obtain ⟨hpos, hbv, hv, hnv', ⟨qcp, hqcp, hqv, hext⟩⟩ :=
      inv.honest_vote_normal v b j (hnorm v b j hm) hj
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, hview, hnv]
      exact ⟨hpos, hbv, hv, hnv', ⟨qcp, hqcp.mono hsub, hqv, hext⟩⟩
    · rw [Function.update_of_ne hji]
      exact ⟨hpos, hbv, hv, hnv', ⟨qcp, hqcp.mono hsub, hqv, hext⟩⟩

/-- Lift `honest_vote_fallback` when validator `i`'s `view` and `fallbackVoteView` are
unchanged and no new fallback votes appear in `net'`. -/
private lemma BaseInvariant.honest_vote_fallback_same {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {net' : Finset (MoonshotMsg P Payload)}
    (hsub : st.network ⊆ net') {i : P} {r' : ValidatorState P Payload}
    (hview : r'.view = (st.validators i).view)
    (hfv : r'.fallbackVoteView = (st.validators i).fallbackVoteView)
    (hfb : ∀ v b j,
      MoonshotMsg.vote .fallback v b j ∈ net' → MoonshotMsg.vote .fallback v b j ∈ st.network) :
    ∀ v b j, MoonshotMsg.vote .fallback v b j ∈ net' → j ∉ F →
      0 < v ∧ b.view = v ∧
        v ≤ (Function.update st.validators i r' j).view ∧
        v ≤ (Function.update st.validators i r' j).fallbackVoteView ∧
        ∃ (highQC : QuorumCert P Payload) (tc : TimeoutCert P Payload),
          tc.ValidIn qs net' ∧ tc.view + 1 = v ∧ HighestQC tc highQC ∧
          DirectlyExtends b highQC.block :=
  fun v b j hm hj => by
    obtain ⟨hpos, hbv, hv, hfv', ⟨hqc, tc, htc, htcv, hhi, hext⟩⟩ :=
      inv.honest_vote_fallback v b j (hfb v b j hm) hj
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, hview, hfv]
      exact ⟨hpos, hbv, hv, hfv', ⟨hqc, tc, htc.mono hsub, htcv, hhi, hext⟩⟩
    · rw [Function.update_of_ne hji]
      exact ⟨hpos, hbv, hv, hfv', ⟨hqc, tc, htc.mono hsub, htcv, hhi, hext⟩⟩

/-- Lift `honest_vote_parent_le_lock` for a pre-existing vote when `r'.lock` is unchanged. -/
private lemma BaseInvariant.honest_vote_parent_le_lock_old {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {i : P} {r' : ValidatorState P Payload}
    (hlock : r'.lock = (st.validators i).lock)
    {k : VoteKind} {v : ℕ} {b bp : Block Payload} {j : P}
    (hold : MoonshotMsg.vote k v b j ∈ st.network) (hj : j ∉ F) (hext : DirectlyExtends b bp) :
    bp.view ≤ (Function.update st.validators i r' j).lock.view := by
  by_cases hji : j = i
  · subst hji; rw [Function.update_self, hlock]
    exact inv.honest_vote_parent_le_lock k v b j bp hold hj hext
  · rw [Function.update_of_ne hji]
    exact inv.honest_vote_parent_le_lock k v b j bp hold hj hext

section BaseInvariantNetStep

variable [DecidableEq Payload]

/-- Lift per-view honest vote uniqueness across inserting a fresh vote `(k, v₀, b₀, i)`. -/
private lemma honest_vote_unique_insert {net : Finset (MoonshotMsg P Payload)}
    {k : VoteKind} {v₀ : ℕ} {b₀ : Block Payload} {i : P}
    (huniq : ∀ v b₁ b₂ j,
      MoonshotMsg.vote k v b₁ j ∈ net → MoonshotMsg.vote k v b₂ j ∈ net → j ∉ F → b₁ = b₂)
    (hfresh : ∀ b', MoonshotMsg.vote k v₀ b' i ∈ net → i ∉ F → False) :
    ∀ v b₁ b₂ j,
      MoonshotMsg.vote k v b₁ j ∈ insert (MoonshotMsg.vote k v₀ b₀ i) net →
      MoonshotMsg.vote k v b₂ j ∈ insert (MoonshotMsg.vote k v₀ b₀ i) net →
      j ∉ F → b₁ = b₂ := by
  intro v b₁ b₂ j h₁ h₂ hj
  rcases Finset.mem_insert.mp h₁ with heq₁ | hold₁ <;>
    rcases Finset.mem_insert.mp h₂ with heq₂ | hold₂
  · obtain ⟨_, _, hb₁, _⟩ := MoonshotMsg.vote.inj heq₁
    obtain ⟨_, _, hb₂, _⟩ := MoonshotMsg.vote.inj heq₂
    exact hb₁.trans hb₂.symm
  · obtain ⟨_, hv_eq, _, hj_eq⟩ := MoonshotMsg.vote.inj heq₁
    subst hv_eq hj_eq
    exact False.elim (hfresh b₂ hold₂ hj)
  · obtain ⟨_, hv_eq, _, hj_eq⟩ := MoonshotMsg.vote.inj heq₂
    subst hv_eq hj_eq
    exact False.elim (hfresh b₁ hold₁ hj)
  · exact huniq v b₁ b₂ j hold₁ hold₂ hj

/-- Lift `honest_vote_timeout_lock` across inserting a vote at `(st.validators i).view` when
`(st.validators i).timeoutView < (st.validators i).view`. -/
private lemma BaseInvariant.honest_vote_timeout_lock_insert {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {k₀ : VoteKind} {b₀ : Block Payload} {i : P}
    (htov : (st.validators i).timeoutView < (st.validators i).view) :
    ∀ k v b' j bp tm,
      MoonshotMsg.vote k v b' j ∈
        insert (MoonshotMsg.vote k₀ (st.validators i).view b₀ i) st.network →
      j ∉ F → DirectlyExtends b' bp →
      MoonshotMsg.timeout tm ∈
        insert (MoonshotMsg.vote k₀ (st.validators i).view b₀ i) st.network →
      tm.sender = j → v ≤ tm.view → bp.view ≤ tm.lock.view := by
  intro k v b' j bp tm hm hj hext htm hsend hle
  have htm' : MoonshotMsg.timeout tm ∈ st.network := by simpa using htm
  rcases Finset.mem_insert.mp hm with heq | hold
  · obtain ⟨_, hv_eq, _, hj_eq⟩ := MoonshotMsg.vote.inj heq
    subst hv_eq hj_eq
    have hto := inv.honest_timeout_le tm htm' (hsend.symm ▸ hj)
    rw [hsend] at hto
    omega
  · exact inv.honest_vote_timeout_lock k v b' j bp tm hold hj hext htm' hsend hle

/-- Broadcasting an honest timeout message for `v' ≥ (st.validators i).view` preserves
`BaseInvariant`. -/
private lemma BaseInvariant.sendTimeout {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {i : P} (hi : i ∉ F) {v' : ℕ}
    (hv' : (st.validators i).view ≤ v') (exp : Bool) :
    let r := st.validators i
    let tm : TimeoutMsg P Payload := ⟨v', r.lock, i⟩
    BaseInvariant qs F
      { network := insert (MoonshotMsg.timeout tm) st.network
        validators := Function.update st.validators i
          { r with
            timerExpired := exp
            timeoutView := max r.timeoutView v'
            timedOutViews := insert v' r.timedOutViews } } := by
  intro r tm
  have hsub : st.network ⊆ insert (MoonshotMsg.timeout tm) st.network := Finset.subset_insert _ _
  have hv_mem : ∀ k v b j,
      MoonshotMsg.vote k v b j ∈ insert (MoonshotMsg.timeout tm) st.network ↔
        MoonshotMsg.vote k v b j ∈ st.network := fun _ _ _ _ => by simp
  refine inv.mk_same_view_lock hsub rfl rfl rfl
    (inv.optVoteView_le_view i) (inv.normalVoteView_le_view i) (inv.fallbackVoteView_le_view i)
    (fun tm' htm' htm'F => by
      rcases Finset.mem_insert.mp htm' with heq | hold
      · cases MoonshotMsg.timeout.inj heq
        rw [Function.update_self]
        exact le_max_right _ _
      · exact forall_update (fun j rv => tm'.sender = j → tm'.view ≤ rv.timeoutView)
          (fun hji => (hji ▸ inv.honest_timeout_le tm' hold htm'F).trans (le_max_left _ _))
          (fun _ hji => hji ▸ inv.honest_timeout_le tm' hold htm'F) tm'.sender rfl)
    (fun v b j hm hj => by
      rw [hv_mem] at hm
      obtain ⟨hpos, hbv, hv, hov, hob, ⟨qcp, hqcp, hqv, hext⟩, hntm⟩ :=
        inv.honest_vote_opt v b j hm hj
      have hntm' : ∀ tm', MoonshotMsg.timeout tm' ∈ insert (MoonshotMsg.timeout tm) st.network →
          tm'.sender = j → tm'.view + 1 ≠ v := by
        intro tm' htm' hsend
        rcases Finset.mem_insert.mp htm' with heq | hold
        · cases MoonshotMsg.timeout.inj heq
          have hji : i = j := hsend
          subst hji
          change v' + 1 ≠ v
          omega
        · exact hntm tm' hold hsend
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]
        exact ⟨hpos, hbv, hv, hov, hob, ⟨qcp, hqcp.mono hsub, hqv, hext⟩, hntm'⟩
      · rw [Function.update_of_ne hji]
        exact ⟨hpos, hbv, hv, hov, hob, ⟨qcp, hqcp.mono hsub, hqv, hext⟩, hntm'⟩)
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_opt_unique v b₁ b₂ j ((hv_mem ..).mp h₁) ((hv_mem ..).mp h₂) hj)
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_opt_normal_eq v b₁ b₂ j ((hv_mem ..).mp h₁) ((hv_mem ..).mp h₂) hj)
    (inv.honest_vote_normal_same hsub rfl rfl (fun _ _ _ hm => (hv_mem ..).mp hm))
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_normal_unique v b₁ b₂ j ((hv_mem ..).mp h₁) ((hv_mem ..).mp h₂) hj)
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_normal_not_fallback v b₁ b₂ j ((hv_mem ..).mp h₁) ((hv_mem ..).mp h₂) hj)
    (inv.honest_vote_fallback_same hsub rfl rfl (fun _ _ _ hm => (hv_mem ..).mp hm))
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_fallback_unique v b₁ b₂ j ((hv_mem ..).mp h₁) ((hv_mem ..).mp h₂) hj)
    (fun k v b j bp hm hj hext => by
      refine inv.honest_vote_parent_le_lock_old ?_ ((hv_mem ..).mp hm) hj hext; rfl)
    (fun k v b j bp tm' hm hj hext htm' hsend hle => by
      rw [hv_mem] at hm
      rcases Finset.mem_insert.mp htm' with heq | hold
      · cases MoonshotMsg.timeout.inj heq
        have hji : i = j := hsend
        subst hji
        exact inv.honest_vote_parent_le_lock k v b i bp hm hi hext
      · exact inv.honest_vote_timeout_lock k v b j bp tm' hm hj hext hold hsend hle)

/-- Casting an honest optimistic vote preserves `BaseInvariant`. -/
private lemma BaseInvariant.step_optVote {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {i : P} (hi : i ∉ F) {b : Block Payload}
    (hbv : b.view = (st.validators i).view)
    (htov : (st.validators i).timeoutView + 1 < (st.validators i).view)
    (hlv : (st.validators i).lock.view + 1 = (st.validators i).view)
    (hextb : DirectlyExtends b (st.validators i).lock.block)
    (hov : (st.validators i).optVoteView < (st.validators i).view)
    (hnv : (st.validators i).normalVoteView < (st.validators i).view) :
    let r := st.validators i
    BaseInvariant qs F
      { network := insert (MoonshotMsg.vote .opt r.view b i) st.network
        validators := Function.update st.validators i
          { r with optVoteView := r.view, optVoteBlock := b } } := by
  intro r
  have hsub : st.network ⊆ insert (MoonshotMsg.vote .opt r.view b i) st.network :=
    Finset.subset_insert _ _
  have htm_mem : ∀ tm,
      MoonshotMsg.timeout tm ∈ insert (MoonshotMsg.vote .opt r.view b i) st.network ↔
        MoonshotMsg.timeout tm ∈ st.network := fun _ => by simp
  have hnorm_mem : ∀ v b' j,
      MoonshotMsg.vote .normal v b' j ∈ insert (MoonshotMsg.vote .opt r.view b i) st.network ↔
        MoonshotMsg.vote .normal v b' j ∈ st.network := fun _ _ _ => by simp
  have hfb_mem : ∀ v b' j,
      MoonshotMsg.vote .fallback v b' j ∈ insert (MoonshotMsg.vote .opt r.view b i) st.network ↔
        MoonshotMsg.vote .fallback v b' j ∈ st.network := fun _ _ _ => by simp
  refine inv.mk_same_view_lock hsub rfl rfl rfl
    (fun _ => le_rfl) (inv.normalVoteView_le_view i) (inv.fallbackVoteView_le_view i)
    (inv.honest_timeout_le_same rfl (fun _ hm => (htm_mem _).mp hm))
    (fun v b' j hm hj => by
      rcases Finset.mem_insert.mp hm with heq | hold
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq
        subst hv_eq hb_eq hj_eq
        rw [Function.update_self]
        refine ⟨inv.view_pos j hj, hbv, le_rfl, le_rfl, fun _ => rfl,
          ⟨r.lock, (inv.lock_valid j hj).mono hsub, hlv, hextb⟩, fun tm htm hsend => ?_⟩
        rw [htm_mem] at htm
        have hle := inv.honest_timeout_le tm htm (hsend.symm ▸ hj)
        rw [hsend] at hle
        change tm.view + 1 ≠ (st.validators j).view
        omega
      · obtain ⟨hpos, hbv', hv', hov', hob', ⟨qcp, hqcp, hqv, hext⟩, hntm⟩ :=
          inv.honest_vote_opt v b' j hold hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]
          refine ⟨hpos, hbv', hv', le_trans hov' (le_of_lt hov),
            fun heq => by change (st.validators j).view = v at heq; omega,
            ⟨qcp, hqcp.mono hsub, hqv, hext⟩,
            fun tm htm hsend => hntm tm ((htm_mem tm).mp htm) hsend⟩
        · rw [Function.update_of_ne hji]
          exact ⟨hpos, hbv', hv', hov', hob', ⟨qcp, hqcp.mono hsub, hqv, hext⟩,
            fun tm htm hsend => hntm tm ((htm_mem tm).mp htm) hsend⟩)
    (honest_vote_unique_insert inv.honest_vote_opt_unique (fun b' hold hi' => by
      have hle := (inv.honest_vote_opt r.view b' i hold hi').2.2.2.1
      dsimp only [r] at hle; omega))
    (fun v b₁ b₂ j h₁ h₂ hj => by
      rw [hnorm_mem] at h₂
      rcases Finset.mem_insert.mp h₁ with heq₁ | hold₁
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq₁
        subst hv_eq hb_eq hj_eq
        have hle := (inv.honest_vote_normal r.view b₂ j h₂ hj).2.2.2.1
        dsimp only [r] at hle; omega
      · exact inv.honest_vote_opt_normal_eq v b₁ b₂ j hold₁ h₂ hj)
    (inv.honest_vote_normal_same hsub rfl rfl (fun _ _ _ hm => (hnorm_mem ..).mp hm))
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_normal_unique v b₁ b₂ j ((hnorm_mem ..).mp h₁) ((hnorm_mem ..).mp h₂) hj)
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_normal_not_fallback v b₁ b₂ j
        ((hnorm_mem ..).mp h₁) ((hfb_mem ..).mp h₂) hj)
    (inv.honest_vote_fallback_same hsub rfl rfl (fun _ _ _ hm => (hfb_mem ..).mp hm))
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_fallback_unique v b₁ b₂ j ((hfb_mem ..).mp h₁) ((hfb_mem ..).mp h₂) hj)
    (fun k v b' j bp hm hj hext => by
      rcases Finset.mem_insert.mp hm with heq | hold
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq
        subst hv_eq hb_eq hj_eq
        rw [Function.update_self]
        have hbp : bp = r.lock.block := hext.unique_parent hextb
        rw [hbp, (inv.lock_valid j hj).block_view_eq]
      · refine inv.honest_vote_parent_le_lock_old ?_ hold hj hext; rfl)
    (inv.honest_vote_timeout_lock_insert (by omega))

/-- Casting an honest normal vote preserves `BaseInvariant`. -/
private lemma BaseInvariant.step_normalVote {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {i : P} (hi : i ∉ F) {b : Block Payload}
    {qc : QuorumCert P Payload} (hqc : qc.ValidIn qs st.network)
    (hcond : sendPrepareNCondition (st.validators i) b qc)
    (hlock : qc.view ≤ (st.validators i).lock.view) :
    let r := st.validators i
    BaseInvariant qs F
      { network := insert (MoonshotMsg.vote .normal r.view b i) st.network
        validators := Function.update st.validators i { r with normalVoteView := r.view } } := by
  intro r
  obtain ⟨hbv, _, hnv, hfv, htov, hopto, hextb, hqcv⟩ := (sendPrepareNCondition_iff ..).mp hcond
  have hsub : st.network ⊆ insert (MoonshotMsg.vote .normal r.view b i) st.network :=
    Finset.subset_insert _ _
  have htm_mem : ∀ tm,
      MoonshotMsg.timeout tm ∈ insert (MoonshotMsg.vote .normal r.view b i) st.network ↔
        MoonshotMsg.timeout tm ∈ st.network := fun _ => by simp
  have hopt_mem : ∀ v b' j,
      MoonshotMsg.vote .opt v b' j ∈ insert (MoonshotMsg.vote .normal r.view b i) st.network ↔
        MoonshotMsg.vote .opt v b' j ∈ st.network := fun _ _ _ => by simp
  have hfb_mem : ∀ v b' j,
      MoonshotMsg.vote .fallback v b' j ∈ insert (MoonshotMsg.vote .normal r.view b i) st.network ↔
        MoonshotMsg.vote .fallback v b' j ∈ st.network := fun _ _ _ => by simp
  refine inv.mk_same_view_lock hsub rfl rfl rfl
    (inv.optVoteView_le_view i) (fun _ => le_rfl) (inv.fallbackVoteView_le_view i)
    (inv.honest_timeout_le_same rfl (fun _ hm => (htm_mem _).mp hm))
    (inv.honest_vote_opt_same hsub rfl rfl rfl
      (fun _ _ _ hm => (hopt_mem ..).mp hm) (fun _ hm => (htm_mem _).mp hm))
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_opt_unique v b₁ b₂ j ((hopt_mem ..).mp h₁) ((hopt_mem ..).mp h₂) hj)
    (fun v b₁ b₂ j h₁ h₂ hj => by
      rw [hopt_mem] at h₁
      rcases Finset.mem_insert.mp h₂ with heq₂ | hold₂
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq₂
        subst hv_eq hb_eq hj_eq
        obtain ⟨_, _, _, hov_ge, hob_eq, _, _⟩ := inv.honest_vote_opt r.view b₁ j h₁ hj
        have hov_le := inv.optVoteView_le_view j hj
        dsimp only [r] at hov_ge hob_eq
        rcases hopto with hlt | hbe
        · omega
        · exact (hob_eq (le_antisymm hov_le hov_ge)).symm.trans hbe
      · exact inv.honest_vote_opt_normal_eq v b₁ b₂ j h₁ hold₂ hj)
    (fun v b' j hm hj => by
      rcases Finset.mem_insert.mp hm with heq | hold
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq
        subst hv_eq hb_eq hj_eq
        rw [Function.update_self]
        exact ⟨inv.view_pos j hj, hbv, le_rfl, le_rfl, ⟨qc, hqc.mono hsub, hqcv, hextb⟩⟩
      · obtain ⟨hpos, hbv', hv', hnv', ⟨qcp, hqcp, hqv, hext⟩⟩ :=
          inv.honest_vote_normal v b' j hold hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]
          exact ⟨hpos, hbv', hv', le_trans hnv' (le_of_lt hnv), ⟨qcp, hqcp.mono hsub, hqv, hext⟩⟩
        · rw [Function.update_of_ne hji]
          exact ⟨hpos, hbv', hv', hnv', ⟨qcp, hqcp.mono hsub, hqv, hext⟩⟩)
    (honest_vote_unique_insert inv.honest_vote_normal_unique (fun b' hold hi' => by
      have hle := (inv.honest_vote_normal r.view b' i hold hi').2.2.2.1
      dsimp only [r] at hle; omega))
    (fun v b₁ b₂ j h₁ h₂ hj => by
      rw [hfb_mem] at h₂
      rcases Finset.mem_insert.mp h₁ with heq₁ | hold₁
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq₁
        subst hv_eq hb_eq hj_eq
        have hle := (inv.honest_vote_fallback r.view b₂ j h₂ hj).2.2.2.1
        dsimp only [r] at hle; omega
      · exact inv.honest_vote_normal_not_fallback v b₁ b₂ j hold₁ h₂ hj)
    (inv.honest_vote_fallback_same hsub rfl rfl (fun _ _ _ hm => (hfb_mem ..).mp hm))
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_fallback_unique v b₁ b₂ j ((hfb_mem ..).mp h₁) ((hfb_mem ..).mp h₂) hj)
    (fun k v b' j bp hm hj hext => by
      rcases Finset.mem_insert.mp hm with heq | hold
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq
        subst hv_eq hb_eq hj_eq
        rw [Function.update_self]
        have hbp : bp = qc.block := hext.unique_parent hextb
        rw [hbp, hqc.block_view_eq]
        exact hlock
      · refine inv.honest_vote_parent_le_lock_old ?_ hold hj hext; rfl)
    (inv.honest_vote_timeout_lock_insert (by omega))

/-- Casting an honest fallback vote preserves `BaseInvariant`. -/
private lemma BaseInvariant.step_fallbackVote {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) {i : P} (hi : i ∉ F) {b : Block Payload}
    {highQC : QuorumCert P Payload} {tc : TimeoutCert P Payload}
    (htc : tc.ValidIn qs st.network) (hhi : HighestQC tc highQC)
    (hbv : b.view = (st.validators i).view)
    (hnv : (st.validators i).normalVoteView < (st.validators i).view)
    (hfv : (st.validators i).fallbackVoteView < (st.validators i).view)
    (htov : (st.validators i).timeoutView < (st.validators i).view)
    (hextb : DirectlyExtends b highQC.block)
    (htcv : tc.view + 1 = (st.validators i).view)
    (hlock : highQC.view ≤ (st.validators i).lock.view) :
    let r := st.validators i
    BaseInvariant qs F
      { network := insert (MoonshotMsg.vote .fallback r.view b i) st.network
        validators := Function.update st.validators i { r with fallbackVoteView := r.view } } := by
  intro r
  have hsub : st.network ⊆ insert (MoonshotMsg.vote .fallback r.view b i) st.network :=
    Finset.subset_insert _ _
  have htm_mem : ∀ tm,
      MoonshotMsg.timeout tm ∈ insert (MoonshotMsg.vote .fallback r.view b i) st.network ↔
        MoonshotMsg.timeout tm ∈ st.network := fun _ => by simp
  have hopt_mem : ∀ v b' j,
      MoonshotMsg.vote .opt v b' j ∈ insert (MoonshotMsg.vote .fallback r.view b i) st.network ↔
        MoonshotMsg.vote .opt v b' j ∈ st.network := fun _ _ _ => by simp
  have hnorm_mem : ∀ v b' j,
      MoonshotMsg.vote .normal v b' j ∈ insert (MoonshotMsg.vote .fallback r.view b i) st.network ↔
        MoonshotMsg.vote .normal v b' j ∈ st.network := fun _ _ _ => by simp
  refine inv.mk_same_view_lock hsub rfl rfl rfl
    (inv.optVoteView_le_view i) (inv.normalVoteView_le_view i) (fun _ => le_rfl)
    (inv.honest_timeout_le_same rfl (fun _ hm => (htm_mem _).mp hm))
    (inv.honest_vote_opt_same hsub rfl rfl rfl
      (fun _ _ _ hm => (hopt_mem ..).mp hm) (fun _ hm => (htm_mem _).mp hm))
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_opt_unique v b₁ b₂ j ((hopt_mem ..).mp h₁) ((hopt_mem ..).mp h₂) hj)
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_opt_normal_eq v b₁ b₂ j ((hopt_mem ..).mp h₁) ((hnorm_mem ..).mp h₂) hj)
    (inv.honest_vote_normal_same hsub rfl rfl (fun _ _ _ hm => (hnorm_mem ..).mp hm))
    (fun v b₁ b₂ j h₁ h₂ hj =>
      inv.honest_vote_normal_unique v b₁ b₂ j ((hnorm_mem ..).mp h₁) ((hnorm_mem ..).mp h₂) hj)
    (fun v b₁ b₂ j h₁ h₂ hj => by
      rw [hnorm_mem] at h₁
      rcases Finset.mem_insert.mp h₂ with heq₂ | hold₂
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq₂
        subst hv_eq hb_eq hj_eq
        have hle := (inv.honest_vote_normal r.view b₁ j h₁ hj).2.2.2.1
        dsimp only [r] at hle; omega
      · exact inv.honest_vote_normal_not_fallback v b₁ b₂ j h₁ hold₂ hj)
    (fun v b' j hm hj => by
      rcases Finset.mem_insert.mp hm with heq | hold
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq
        subst hv_eq hb_eq hj_eq
        rw [Function.update_self]
        exact ⟨inv.view_pos j hj, hbv, le_rfl, le_rfl,
          ⟨highQC, tc, htc.mono hsub, htcv, hhi, hextb⟩⟩
      · obtain ⟨hpos, hbv', hv', hfv', ⟨hqc', tc', htc', htcv', hhi', hext⟩⟩ :=
          inv.honest_vote_fallback v b' j hold hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]
          exact ⟨hpos, hbv', hv', le_trans hfv' (le_of_lt hfv),
            ⟨hqc', tc', htc'.mono hsub, htcv', hhi', hext⟩⟩
        · rw [Function.update_of_ne hji]
          exact ⟨hpos, hbv', hv', hfv', ⟨hqc', tc', htc'.mono hsub, htcv', hhi', hext⟩⟩)
    (honest_vote_unique_insert inv.honest_vote_fallback_unique (fun b' hold hi' => by
      have hle := (inv.honest_vote_fallback r.view b' i hold hi').2.2.2.1
      dsimp only [r] at hle; omega))
    (fun k v b' j bp hm hj hext => by
      rcases Finset.mem_insert.mp hm with heq | hold
      · obtain ⟨_, hv_eq, hb_eq, hj_eq⟩ := MoonshotMsg.vote.inj heq
        subst hv_eq hb_eq hj_eq
        rw [Function.update_self]
        have hbp : bp = highQC.block := hext.unique_parent hextb
        have hvalid := (hhi.valid_and_view_lt htc).1
        rw [hbp, hvalid.block_view_eq]
        exact hlock
      · refine inv.honest_vote_parent_le_lock_old ?_ hold hj hext; rfl)
    (inv.honest_vote_timeout_lock_insert (by omega))

/-- Adding an optional optimistic proposal preserves `BaseInvariant`. -/
private lemma BaseInvariant.addOptProposal {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) (i : P) (v : ℕ) (b : Block Payload)
    (optPayload : Option Payload) :
    BaseInvariant qs F
      { st with network := addOptProposal leader i v b optPayload st.network } :=
  inv.mono_net_no_honest (subset_addOptProposal leader i v b optPayload st.network)
    (fun _ _ _ _ _ hm => vote_mem_addOptProposal_iff.mp hm)
    (fun _ _ hm => timeout_mem_addOptProposal_iff.mp hm)

/-- Every single step of `moonshotStep` preserves `BaseInvariant`. -/
private lemma baseInvariant_step {st : MoonshotState P Payload}
    (inv : BaseInvariant qs F st) (act : MoonshotAction P Payload) :
    BaseInvariant qs F (moonshotStep qs leader f F st act) := by
  cases act with
  | proposeNormal v pl qc =>
    rw [moonshotStep_proposeNormal]
    dsimp only
    split_ifs with hg
    · have inv₁ := inv.step_applyQC (i := leader v) hg.2.2.1
      exact inv₁.mono_net_no_honest (Finset.subset_insert _ _)
        (fun _ _ _ _ _ hm => by simpa using hm)
        (fun _ _ hm => by simpa using hm)
    · exact inv
  | proposeFallback v pl highQC tc =>
    rw [moonshotStep_proposeFallback]
    dsimp only
    split_ifs with hg
    · have hvalid := (hg.2.2.2.2.1.valid_and_view_lt hg.2.2.1).1
      have inv₁ := inv.step_applyTC tc (i := leader v)
      have inv₂ := inv₁.step_applyQC (i := leader v) hvalid
      simp only [Function.update_idem, Function.update_self] at inv₂
      exact inv₂.mono_net_no_honest (Finset.subset_insert _ _)
        (fun _ _ _ _ _ hm => by simpa using hm)
        (fun _ _ hm => by simpa using hm)
    · exact inv
  | qcProcessing i qc =>
    rw [moonshotStep_qcProcessing]
    split_ifs with hg
    · exact inv.step_applyQC (i := i) hg.2
    · exact inv
  | optProposalProcessing i b optPayload =>
    rw [moonshotStep_optProposalProcessing]
    dsimp only
    split_ifs with hg
    · obtain ⟨hi, _, hbv, _, htov, hlv, hextb, hov, hnv, _⟩ := hg
      have inv₁ := inv.step_optVote hi hbv htov hlv hextb hov hnv
      exact inv₁.addOptProposal (leader := leader) i (st.validators i).view b optPayload
    · exact inv
  | normalProposalProcessing i b qc optPayload =>
    rw [moonshotStep_normalProposalProcessing]
    dsimp only
    split_ifs with hg
    · obtain ⟨hi, hqc, _, hcond⟩ := hg
      have inv₁ := inv.step_applyQC (i := i) hqc
      have hlock : qc.view ≤ (applyQC (st.validators i) qc).lock.view :=
        applyQC_lock_view_ge_qc (st.validators i) qc
      have inv₂ := inv₁.step_normalVote hi hqc
        (by simpa only [Function.update_self] using hcond)
        (by simpa only [Function.update_self] using hlock)
      simp only [Function.update_idem, Function.update_self] at inv₂
      exact inv₂.addOptProposal (leader := leader) i (applyQC (st.validators i) qc).view b
        optPayload
    · exact inv
  | fallbackProposalProcessing i b highQC tc optPayload =>
    rw [moonshotStep_fallbackProposalProcessing]
    dsimp only
    split_ifs with hg
    · obtain ⟨hi, htc, hhi, _, hbv, _, hnv, hfv, htov, hextb, htcv⟩ := hg
      have hvalid := (hhi.valid_and_view_lt htc).1
      have inv₁ := inv.step_applyTC tc (i := i)
      have inv₂ := inv₁.step_applyQC (i := i) hvalid
      simp only [Function.update_idem, Function.update_self] at inv₂
      have hlock : highQC.view ≤ (applyQC (applyTC (st.validators i) tc) highQC).lock.view :=
        applyQC_lock_view_ge_qc _ highQC
      have inv₃ := inv₂.step_fallbackVote hi htc hhi
        (by simpa only [Function.update_self] using hbv)
        (by simpa only [Function.update_self] using hnv)
        (by simpa only [Function.update_self] using hfv)
        (by simpa only [Function.update_self] using htov) hextb
        (by simpa only [Function.update_self] using htcv)
        (by simpa only [Function.update_self] using hlock)
      simp only [Function.update_idem, Function.update_self] at inv₃
      exact inv₃.addOptProposal (leader := leader) i
        (applyQC (applyTC (st.validators i) tc) highQC).view b optPayload
    · exact inv
  | timerExpire i =>
    rw [moonshotStep_timerExpire]
    dsimp only
    by_cases hi : i ∉ F
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
      by_cases hnot : (st.validators i).view ∉ (st.validators i).timedOutViews
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnot)]
        exact inv.sendTimeout hi le_rfl true
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        exact inv.update_validator (i := i) { st.validators i with timerExpired := true }
          le_rfl (inv.lock_lt_view i) (inv.lock_valid i) le_rfl le_rfl
          rfl rfl rfl rfl (inv.directCommitted_spec i)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
      exact inv
  | timeoutSync i v' tms =>
    rw [moonshotStep_timeoutSync]
    dsimp only
    split_ifs with hg
    · exact inv.sendTimeout hg.1 hg.2.1 (st.validators i).timerExpired
    · exact inv
  | tcProcessing i tc =>
    rw [moonshotStep_tcProcessing]
    dsimp only
    by_cases hg : i ∉ F ∧ tc.ValidIn qs st.network
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
      by_cases hto : (st.validators i).view ≤ tc.view ∧
          tc.view ∉ (st.validators i).timedOutViews
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hto)]
        have inv₁ := inv.sendTimeout hg.1 hto.1 (st.validators i).timerExpired
        have inv₂ := inv₁.step_applyTC tc (i := i)
        simpa only [Function.update_idem, Function.update_self] using inv₂
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hto)]
        exact inv.step_applyTC tc (i := i)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
      exact inv
  | directCommit i qc₁ qc₂ =>
    rw [moonshotStep_directCommit]
    dsimp only
    split_ifs with hg
    · obtain ⟨hi, hqc₁, hqc₂, hvw, hext⟩ := hg
      have inv₁ := inv.step_applyQC (i := i) hqc₁
      have inv₂ := inv₁.step_applyQC (i := i) hqc₂
      simp only [Function.update_idem, Function.update_self] at inv₂
      have inv₃ := inv₂.update_validator (i := i)
        (applyDirectCommit (applyQC (applyQC (st.validators i) qc₁) qc₂) qc₁.block)
        (by simp)
        (fun h => by simpa using inv₂.lock_lt_view i h)
        (fun h => by simpa using inv₂.lock_valid i h)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun h b hb => by
          simp only [applyDirectCommit_directCommitted, Finset.mem_insert] at hb
          rcases hb with rfl | hold
          · exact ⟨qc₁, qc₂, hqc₁, hqc₂, rfl, hvw, hext⟩
          · exact inv₂.directCommitted_spec i h b (by simpa only [Function.update_self] using hold))
      simpa only [Function.update_idem] using inv₃
    · exact inv
  | byzSend m =>
    rw [moonshotStep_byzSend]
    split_ifs with hmF
    · exact inv.mono_net_no_honest (Finset.subset_insert _ _)
        (fun k v b j hj hm => by
          rcases Finset.mem_insert.mp hm with heq | hold
          · subst heq; exact absurd hmF hj
          · exact hold)
        (fun tm htmF hm => by
          rcases Finset.mem_insert.mp hm with heq | hold
          · subst heq; exact absurd hmF htmF
          · exact hold)
    · exact inv

/-- Every reachable Pipelined Moonshot configuration satisfies `BaseInvariant`. -/
theorem MoonshotReachable.baseInvariant {st : MoonshotState P Payload}
    (hst : MoonshotReachable qs leader f F st) : BaseInvariant qs F st := by
  induction hst with
  | init => exact baseInvariant_init
  | step act _ ih => exact baseInvariant_step ih act

end BaseInvariantNetStep

end BaseInvariantProofs

end Papers.arxiv_2403_16637
