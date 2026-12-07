module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Bora, Pham Duc Minh, Tim A. C.
   Willemse, "Modelling the Raft Distributed Consensus Protocol in mCRL2", arXiv:2403.18916,
   https://arxiv.org/abs/2403.18916, DOI: https://doi.org/10.4204/EPTCS.399.4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18916.Defs

import Papers.arxiv_2403_18916.SafetyCommit

/-!
# Raft Safety Theorems

This module proves all safety properties of the Raft protocol modelled in `Defs.lean`
(`arXiv:2403.18916`, Section 3, `main.tex:463-577`), universally for every cluster
configuration `cfg : RaftConfig` (arbitrary `numberOfServers`, `numberOfClientRequests`,
`maxTerm`, `networkSize`, reliable or lossy network, with or without crashes and recovery).

## Main results

- `leader_append_only`: a leader's log only grows by appending (`main.tex:478`).
- `election_safety`: the Election Safety modal μ-calculus formula (`main.tex:491-494`).
- `not_two_distinct_leaders_of_maxTerm_le_one`: necessity of `maxTerm ≥ 2` for two distinct
  leaders (`main.tex:511`).
- `log_matching_full` and `log_matching`: full 0-indexed and literal Log Matching formulas
  (`main.tex:529-536`).
- `leader_completeness`: 1-indexed Leader Completeness (`main.tex:548-555`).
- `state_machine_safety_full` and `state_machine_safety`: full 0-indexed and literal State
  Machine Safety formulas (`main.tex:564-573`).
-/

public section

namespace Papers.arxiv_2403_18916

open Cslib

/-- **Leader Append-Only** (`main.tex:478`): a leader never overwrites or deletes entries in
its log; between any two reachable states where node `u` is `leader` in the same term, its
earlier log is a prefix of its later log. -/
theorem leader_append_only (cfg : RaftConfig) {μs₁ μs₂ : List Action} {s₁ s₂ : GlobalState}
    {u : ℕ} (h1 : (raftLTS cfg).MTr (initState cfg) μs₁ s₁)
    (h2 : (raftLTS cfg).MTr s₁ μs₂ s₂)
    (hu : u < cfg.numberOfServers)
    (hlead1 : (s₁.nodes u).role = .leader)
    (hlead2 : (s₂.nodes u).role = .leader)
    (hterm : (s₁.nodes u).currentTerm = (s₂.nodes u).currentTerm) :
    (s₁.nodes u).log <+: (s₂.nodes u).log := by
  obtain ⟨h₁, inv₁, cinv₁⟩ := fullInv_reachable h1
  obtain ⟨h₂, inv₂, _, hext⟩ := fullInv_mTr inv₁ cinv₁ h2
  rw [(inv₁.leader_eq u hu hlead1).2.1, (inv₂.leader_eq u hu hlead2).2.1, hterm]
  exact hext.2.2.2.2.2.1 (s₂.nodes u).currentTerm

/-- **Election Safety** (`main.tex:485-498`): for every Raft configuration `cfg`, at most one
leader can ever be elected in any term. -/
theorem election_safety (cfg : RaftConfig) :
    initState cfg ∈ electionSafetyFormula cfg := by
  rw [mem_electionSafetyFormula_iff]
  intro μs₁ s₁ h1 id1 termx s₁' htr1 μs₂ s₂ h2 id2 hne s₂' htr2
  rw [raftLTS_tr, raftStep_exposeLeader_iff] at htr1 htr2
  rcases htr1 with ⟨rfl, hid1, hlead1, rfl⟩
  rcases htr2 with ⟨rfl, hid2, hlead2, hterm2⟩
  obtain ⟨h₁, inv₁, cinv₁⟩ := fullInv_reachable h1
  obtain ⟨h₂, inv₂, _, hext⟩ := fullInv_mTr inv₁ cinv₁ h2
  have hel1 : h₁.electedLeader (s₁'.nodes id1).currentTerm = some id1 :=
    (inv₁.leader_eq id1 hid1 hlead1).1
  have hel2 : h₂.electedLeader (s₁'.nodes id1).currentTerm = some id2 := by
    rw [← hterm2]; exact (inv₂.leader_eq id2 hid2 hlead2).1
  have hel1' : h₂.electedLeader (s₁'.nodes id1).currentTerm = some id1 :=
    hext.2.2.2.1 _ id1 hel1
  rw [hel1'] at hel2
  exact hne (Option.some.inj hel2)

/-- **Necessity of at least two terms for two distinct leaders** (`main.tex:511`): when
`cfg.maxTerm ≤ 1`, it is impossible for two distinct nodes to both be elected leader. -/
theorem not_two_distinct_leaders_of_maxTerm_le_one (cfg : RaftConfig) (hT : cfg.maxTerm ≤ 1) :
    initState cfg ∉ twoDistinctLeadersFormula cfg := by
  rw [mem_twoDistinctLeadersFormula_iff]
  rintro ⟨μs₁, s₁, id1, termx, s₁', μs₂, s₂, id2, termy, s₂', h1, htr1, h2, hne, htr2⟩
  rw [raftLTS_tr, raftStep_exposeLeader_iff] at htr1 htr2
  rcases htr1 with ⟨rfl, hid1, hlead1, rfl⟩
  rcases htr2 with ⟨rfl, hid2, hlead2, rfl⟩
  obtain ⟨h₁, inv₁, cinv₁⟩ := fullInv_reachable h1
  obtain ⟨h₂, inv₂, _, hext⟩ := fullInv_mTr inv₁ cinv₁ h2
  have hel1 := (inv₁.leader_eq id1 hid1 hlead1).1
  have hel2 := (inv₂.leader_eq id2 hid2 hlead2).1
  have ht1Pos := (inv₁.elected_prop _ id1 hel1).1
  have ht1Max := (inv₁.elected_prop _ id1 hel1).2.1
  have ht2Pos := (inv₂.elected_prop _ id2 hel2).1
  have ht2Max := (inv₂.elected_prop _ id2 hel2).2.1
  have htEq : (s₁'.nodes id1).currentTerm = (s₂'.nodes id2).currentTerm := by omega
  have hel1' := hext.2.2.2.1 _ id1 hel1
  rw [← htEq, hel1'] at hel2
  exact hne (Option.some.inj hel2)

/-- **Full 0-indexed Log Matching** (`main.tex:522-539`): if two exposed logs share an entry
with the same term at 0-indexed position `index`, then they are identical on all entries
`0 .. index` (`slice(_, 0, index + 1)`). -/
theorem log_matching_full (cfg : RaftConfig) :
    initState cfg ∈ logMatchingFullFormula cfg := by
  rw [mem_logMatchingFullFormula_iff]
  intro μs₁ s₁ h1 id1 term1 ci1 log1 _ s₁' htr1 μs₂ s₂ h2 id2 term2 idx ci2 log2
    hi1 hi2 _ _ htermEq s₂' htr2
  rw [raftLTS_tr, raftStep_exposeLog_iff] at htr1 htr2
  rcases htr1 with ⟨rfl, hid1, _, rfl, rfl, rfl⟩
  rcases htr2 with ⟨rfl, hid2, _, rfl, rfl, rfl⟩
  obtain ⟨h₁, inv₁, cinv₁⟩ := fullInv_reachable h1
  obtain ⟨h₂, inv₂, _, hext⟩ := fullInv_mTr inv₁ cinv₁ h2
  have hm1 := ((inv₁.node_log_prop id1 hid1).2.1 idx hi1).2
  have hm2 := ((inv₂.node_log_prop id2 hid2).2.1 idx hi2).2
  rcases hext.2.2.2.2.2.1 ((s₁'.nodes id1).log[idx]'hi1).term with ⟨sfx, hsfx⟩
  have hm1' : HasPrefix (s₁'.nodes id1).log (h₂.leaderLog ((s₁'.nodes id1).log[idx]'hi1).term)
      (idx + 1) := by
    rw [← hsfx]; exact hasPrefix_append_right hm1
  rw [htermEq] at hm1'
  have hp := hasPrefix_trans hm1' (hasPrefix_symm hm2)
  simpa [slice_zero] using hp.2.2

/-- **Literal Log Matching** (`main.tex:529-536`): direct corollary of `log_matching_full`
matching the paper's literal mCRL2 formula with `slice(_, 1, index + 1)`. -/
theorem log_matching (cfg : RaftConfig) :
    initState cfg ∈ logMatchingFormula cfg := by
  have hfull := log_matching_full cfg
  rw [mem_logMatchingFullFormula_iff] at hfull
  rw [mem_logMatchingFormula_iff]
  intro μs₁ s₁ h1 id1 term1 ci1 log1 hne1 s₁' htr1 μs₂ s₂ h2 id2 term2 idx ci2 log2
    hi1 hi2 hneId hne2 hEntryEq s₂' htr2
  have htake := hfull μs₁ s₁ h1 id1 term1 ci1 log1 hne1 s₁' htr1 μs₂ s₂ h2 id2 term2 idx ci2 log2
    hi1 hi2 hneId hne2 (congrArg LogEntry.term hEntryEq) s₂' htr2
  simp only [slice_zero] at htake
  exact slice_eq_of_take_eq htake

/-- **Leader Completeness** (`main.tex:541-556`): for every Raft configuration `cfg`, every
entry committed in term `term1` via `advanceCommitIndex` (at 1-indexed position `index`,
i.e., 0-indexed `index - 1`) is present at the same index in the log of every leader in every
higher term `term2 > term1`. -/
theorem leader_completeness (cfg : RaftConfig) :
    initState cfg ∈ leaderCompletenessFormula cfg := by
  rw [mem_leaderCompletenessFormula_iff]
  intro μs₁ s₁ h1 curCI nextCI term1 log1 s₁' htr1 μs₂ s₂ h2 term2 idx log2
    hltTerm hgtCur hleNext s₂' htr2
  rw [raftLTS_tr] at htr1 htr2
  cases htr1 with
  | @advanceCommitIndex u1 hu1 hlead1 hnone1 hok =>
    rw [raftStep_exposeLogLeader_iff] at htr2
    rcases htr2 with ⟨rfl, u2, hu2, hlead2, rfl, rfl⟩
    obtain ⟨h₁, inv₁, cinv₁⟩ := fullInv_reachable h1
    have hstep : RaftStep cfg s₁
        (.advanceCommitIndex (s₁.nodes u1).commitIndex
          (findMaxAgreeIndex cfg.numberOfServers (s₁.nodes u1).log.length (s₁.nodes u1).matchIndex)
          (s₁.nodes u1).currentTerm (s₁.nodes u1).log) _ :=
      RaftStep.advanceCommitIndex hu1 hlead1 hnone1 hok
    rw [isAdvanceCommitIndexOk_iff] at hok
    obtain ⟨hMid, invMid, hext1⟩ := coreInv_step inv₁ hstep
    have cinvMid := commitInv_step inv₁ cinv₁ hext1 hstep
    obtain ⟨h₂, inv₂, _, hext2⟩ := fullInv_mTr invMid cinvMid h2
    have hnextPos : 0 < findMaxAgreeIndex cfg.numberOfServers (s₁.nodes u1).log.length
        (s₁.nodes u1).matchIndex := by omega
    obtain ⟨hel1, hlog1Eq, _, hmi0, hmiAck⟩ := inv₁.leader_eq u1 hu1 hlead1
    have hagree := majority_le_findNoOfServersAgree_findMaxAgreeIndex hnextPos
    rw [findNoOfServersAgree_eq] at hagree
    let nextCI' := findMaxAgreeIndex cfg.numberOfServers (s₁.nodes u1).log.length
      (s₁.nodes u1).matchIndex
    have hnotMem : u1 ∉ (Finset.range cfg.numberOfServers).filter
        (fun j => nextCI' ≤ (s₁.nodes u1).matchIndex j) := by
      simp only [Finset.mem_filter, hmi0]; omega
    have hsub : insert u1 ((Finset.range cfg.numberOfServers).filter
        (fun j => nextCI' ≤ (s₁.nodes u1).matchIndex j)) ⊆
        (Finset.range cfg.numberOfServers).filter
          (fun v => nextCI' ≤ h₁.ackedInTerm (s₁.nodes u1).currentTerm v) := by
      intro v hv; rw [Finset.mem_insert] at hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
      rcases hv with rfl | ⟨hvR, hvM⟩
      · refine ⟨hu1, ?_⟩
        rw [(inv₁.leaderLog_prop _).2.2.2.2 v hel1, ← hlog1Eq]; exact hok.2.1
      · exact ⟨hvR, le_trans hvM (hmiAck v hvR)⟩
    have hcard : majority cfg.numberOfServers ≤
        ((Finset.range cfg.numberOfServers).filter
          (fun v => nextCI' ≤ h₁.ackedInTerm (s₁.nodes u1).currentTerm v)).card := by
      have h1Card : (insert u1 ((Finset.range cfg.numberOfServers).filter
          (fun j => nextCI' ≤ (s₁.nodes u1).matchIndex j))).card =
          1 + ((Finset.range cfg.numberOfServers).filter
            (fun j => nextCI' ≤ (s₁.nodes u1).matchIndex j)).card := by
        rw [Finset.card_insert_of_notMem hnotMem]; omega
      exact le_trans hagree (h1Card ▸ Finset.card_le_card hsub)
    have hq₁ : IsQuorumReplicated cfg.numberOfServers h₁ (s₁.nodes u1).currentTerm nextCI' :=
      ⟨by rw [hel1]; simp, hnextPos, hlog1Eq ▸ hok.2.1, hlog1Eq ▸ hok.2.2, hcard⟩
    have hq₂ := isQuorumReplicated_of_histExtends hq₁ (histExtends_trans hext1 hext2)
    have hel2 := (inv₂.leader_eq u2 hu2 hlead2).1
    have hlog2Eq := (inv₂.leader_eq u2 hu2 hlead2).2.1
    have hpref := leader_completeness_of_coreInv inv₂ hq₂ (s₂'.nodes u2).currentTerm hltTerm
      (by rw [hel2]; simp)
    rcases (histExtends_trans hext1 hext2).2.2.2.2.2.1 (s₁.nodes u1).currentTerm with ⟨sfx, hsfx⟩
    have hprefLog : HasPrefix (s₁.nodes u1).log (s₂'.nodes u2).log nextCI' := by
      rw [hlog2Eq, hlog1Eq]
      have hp1 : HasPrefix (h₁.leaderLog (s₁.nodes u1).currentTerm)
          (h₂.leaderLog (s₁.nodes u1).currentTerm) nextCI' := by
        rw [← hsfx]; exact hasPrefix_append_right (hasPrefix_refl (hlog1Eq ▸ hok.2.1))
      exact hasPrefix_trans hp1 (hasPrefix_symm hpref)
    have hidxLt : idx - 1 < nextCI' := by omega
    have hidxLt1 : idx - 1 < (s₁.nodes u1).log.length := Nat.lt_of_lt_of_le hidxLt hprefLog.1
    have hidxLt2 : idx - 1 < (s₂'.nodes u2).log.length := Nat.lt_of_lt_of_le hidxLt hprefLog.2.1
    let e := (s₁.nodes u1).log[idx - 1]'hidxLt1
    have hgetEq := hasPrefix_getElem hprefLog hidxLt
    refine ⟨e, List.getElem?_eq_getElem hidxLt1, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hidxLt2, ← hgetEq]
    · dsimp only [e]; rw [hgetEq]; exact List.getElem_mem hidxLt2

/-- **Full 0-indexed State Machine Safety** (`main.tex:557-576`): for every Raft configuration
`cfg`, if a node exposes a log with `commitIndex1 > 0` and later another node exposes a log
with `commitIndex2 ≥ commitIndex1`, their committed prefixes `slice(_, 0, commitIndex1)`
coincide. -/
theorem state_machine_safety_full (cfg : RaftConfig) :
    initState cfg ∈ stateMachineSafetyFullFormula cfg := by
  rw [mem_stateMachineSafetyFullFormula_iff]
  intro μs₁ s₁ h1 id1 term1 ci1 log1 hci1Pos s₁' htr1 μs₂ s₂ h2 id2 term2 ci2 log2 _ hciLe s₂' htr2
  rw [raftLTS_tr, raftStep_exposeLog_iff] at htr1 htr2
  rcases htr1 with ⟨rfl, hid1, _, rfl, rfl, rfl⟩
  rcases htr2 with ⟨rfl, hid2, _, rfl, rfl, rfl⟩
  obtain ⟨h₁, inv₁, cinv₁⟩ := fullInv_reachable h1
  obtain ⟨h₂, inv₂, cinv₂, hext⟩ := fullInv_mTr inv₁ cinv₁ h2
  obtain ⟨t₁, k₁, _, hq₁, hle1, hp1⟩ := cinv₁.node_commit id1 hid1 hci1Pos
  obtain ⟨t₂, k₂, _, hq₂, hle2, hp2⟩ :=
    cinv₂.node_commit id2 hid2 (Nat.lt_of_lt_of_le hci1Pos hciLe)
  have hq₁' := isQuorumReplicated_of_histExtends hq₁ hext
  rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx₁, hsfx₁⟩
  have hp1' : HasPrefix (s₁'.nodes id1).log (h₂.leaderLog t₁) (s₁'.nodes id1).commitIndex := by
    rw [← hsfx₁]; exact hasPrefix_append_right hp1
  have hp2' : HasPrefix (s₂'.nodes id2).log (h₂.leaderLog t₂) (s₁'.nodes id1).commitIndex :=
    hasPrefix_mono hciLe hp2
  have hEqTake : (s₁'.nodes id1).log.take (s₁'.nodes id1).commitIndex =
      (s₂'.nodes id2).log.take (s₁'.nodes id1).commitIndex := by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hlc := leader_completeness_of_coreInv inv₂ hq₁' t₂ hlt hq₂.1
      have h12 := hasPrefix_trans hp1' (hasPrefix_symm (hasPrefix_mono hle1 hlc))
      exact (hasPrefix_trans h12 (hasPrefix_symm hp2')).2.2
    · exact (hasPrefix_trans hp1' (hasPrefix_symm hp2')).2.2
    · have hlc := leader_completeness_of_coreInv inv₂ hq₂ t₁ hgt hq₁'.1
      have h12 := hasPrefix_trans hp1' (hasPrefix_mono (le_trans hciLe hle2) hlc)
      exact (hasPrefix_trans h12 (hasPrefix_symm hp2')).2.2
  simpa [slice_zero] using hEqTake

/-- **Literal State Machine Safety** (`main.tex:564-573`): direct corollary of
`state_machine_safety_full` matching the paper's literal mCRL2 formula with
`slice(_, 1, commitIndex1)`. -/
theorem state_machine_safety (cfg : RaftConfig) :
    initState cfg ∈ stateMachineSafetyFormula cfg := by
  have hfull := state_machine_safety_full cfg
  rw [mem_stateMachineSafetyFullFormula_iff] at hfull
  rw [mem_stateMachineSafetyFormula_iff]
  intro μs₁ s₁ h1 id1 term1 ci1 log1 hci1Pos s₁' htr1 μs₂ s₂ h2 id2 term2 ci2 log2 hne
    hciLe s₂' htr2
  have htake := hfull μs₁ s₁ h1 id1 term1 ci1 log1 hci1Pos s₁' htr1 μs₂ s₂ h2 id2 term2 ci2 log2
    hne hciLe s₂' htr2
  simp only [slice_zero] at htake
  exact slice_eq_of_take_eq htake

end Papers.arxiv_2403_18916
