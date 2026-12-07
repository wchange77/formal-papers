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

public import Papers.arxiv_2403_18916.SafetyInv

import Mathlib.Data.Finset.Card

/-!
# Raft Single-Step Core Invariant Preservation

This module establishes single-step preservation of the Layer-1 invariant `CoreInv` across
all 18 constructors of `RaftStep` (`coreInv_step`).

## Main results

- `coreInv_step`: every `RaftStep` transition preserves `CoreInv` monotonically in `HistExtends`.
-/

public section

namespace Papers.arxiv_2403_18916

open Cslib

/-! ## Core-History Step Lemmas (`clientCommand`, `becomeLeader`, `AppendEntries`) -/

private theorem term_votes_of_same_term_voted {cfg : RaftConfig} {s s' : GlobalState}
    {h h' : ProofHistory} (inv : CoreInv cfg s h)
    (hterm : ∀ i < cfg.numberOfServers, (s'.nodes i).currentTerm = (s.nodes i).currentTerm)
    (hvoted : ∀ i < cfg.numberOfServers, (s'.nodes i).votedFor = (s.nodes i).votedFor)
    (hvin : h'.votedIn = h.votedIn) :
    (∀ i < cfg.numberOfServers, (s'.nodes i).currentTerm ≤ cfg.maxTerm) ∧
    (∀ i < cfg.numberOfServers, ∀ c, (s'.nodes i).votedFor = some c →
      h'.votedIn (s'.nodes i).currentTerm i = some c) ∧
    (∀ i < cfg.numberOfServers, (s'.nodes i).votedFor = none →
      h'.votedIn (s'.nodes i).currentTerm i = none) ∧
    (∀ i < cfg.numberOfServers, ∀ t, (s'.nodes i).currentTerm < t → h'.votedIn t i = none) :=
  ⟨fun i hi => hterm i hi ▸ inv.term_le_max i hi,
   fun i hi c hc => by rw [hvin, hterm i hi]; exact inv.voted_cur i hi c (hvoted i hi ▸ hc),
   fun i hi hn => by rw [hvin, hterm i hi]; exact inv.voted_none i hi (hvoted i hi ▸ hn),
   fun i hi t ht => by rw [hvin]; exact inv.voted_future i hi t (hterm i hi ▸ ht)⟩

private theorem coreInv_clientCommand {cfg : RaftConfig} {s : GlobalState} {h : ProofHistory}
    (inv : CoreInv cfg s h) {u : ℕ} (hu : u < cfg.numberOfServers)
    (hlead : (s.nodes u).role = .leader) :
    let e : LogEntry := ⟨(s.nodes u).currentTerm, s.clientNextID⟩
    let s' : GlobalState :=
      { s with
        clientNextID := s.clientNextID + 1
        nodes := Function.update s.nodes u
          { s.nodes u with log := (s.nodes u).log ++ [e] } }
    ∃ h', CoreInv cfg s' h' ∧ HistExtends h h' := by
  intro e s'
  let t := (s.nodes u).currentTerm
  obtain ⟨hel, hlogEq, hnext, hmi0, hmiAck⟩ := inv.leader_eq u hu hlead
  obtain ⟨htpos, _, _, _, _, _, _, _⟩ := inv.elected_prop t u hel
  obtain ⟨_, hllMono, hllMatch, hllUpper, hllAck⟩ := inv.leaderLog_prop t
  let newL := h.leaderLog t ++ [e]
  let h' : ProofHistory :=
    { h with
      leaderLog := fun t' => if t' = t then newL else h.leaderLog t'
      ackedInTerm := fun t' v =>
        if t' = t ∧ v = u then newL.length else h.ackedInTerm t' v }
  have hackEq : h.ackedInTerm t u = (h.leaderLog t).length := hllAck u hel
  have hext : HistExtends h h' := by
    refine ⟨fun _ _ _ x => x, fun _ _ _ x => x, fun _ _ _ x => x, fun _ _ x => x,
      fun _ _ => rfl, fun t' => ?_, fun t' v => ?_⟩
    · simp only [h']; split_ifs with ht'
      · subst ht'; exact ⟨[e], rfl⟩
      · exact List.prefix_refl _
    · simp only [h']; split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩; rw [hackEq]; simp [newL]
      · exact le_rfl
  have hnewTerm : ∀ t' i (hi : i < (h'.leaderLog t').length),
      (h.leaderLog t').length ≤ i → ((h'.leaderLog t')[i]'hi).term = t' := by
    intro t' i hi hge
    by_cases ht' : t' = t
    · subst ht'
      simp only [h', ↓reduceIte, newL, List.length_append, List.length_singleton] at hi ⊢
      have hieq : i = (h.leaderLog t).length := by omega
      subst hieq; simp [e, t]
    · simp only [h', ht', ↓reduceIte] at hi
      omega
  have hnewL_mono : LogTermMono newL := logTermMono_append_singleton hllMono hllUpper htpos
  have hnewL_upper : LogUpperTerm newL t := by
    intro x hx
    simp only [newL, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hllUpper x hx
    · exact le_rfl
  have hnewL_match : LogMatchesLeader newL h' := by
    intro k hk
    simp only [newL, List.length_append, List.length_singleton] at hk
    by_cases hlt : k < (h.leaderLog t).length
    · have hget : newL[k]'(by simp [newL]; omega) = (h.leaderLog t)[k]'hlt := by
        simp [newL, List.getElem_append_left hlt]
      rw [hget]
      obtain ⟨hne, hp⟩ := hllMatch k hlt
      refine ⟨hne, ?_⟩
      have hp1 : HasPrefix newL (h.leaderLog ((h.leaderLog t)[k]'hlt).term) (k + 1) := by
        refine ⟨by simp [newL]; omega, hp.2.1, ?_⟩
        rw [List.take_append_of_le_length (by omega)]; exact hp.2.2
      rcases hext.2.2.2.2.2.1 ((h.leaderLog t)[k]'hlt).term with ⟨sfx, hsfx⟩
      rw [← hsfx]; exact hasPrefix_append_right hp1
    · have hkeq : k = (h.leaderLog t).length := by omega
      subst hkeq
      have hget : newL[(h.leaderLog t).length]'(by simp [newL]) = e := by simp [newL]
      rw [hget]
      have htermE : e.term = t := rfl
      rw [htermE]
      refine ⟨by rw [hel]; simp, ?_⟩
      simp only [h', ↓reduceIte]
      exact hasPrefix_refl (by simp [newL])
  have hnot_hasPref : ∀ {t₁ t' k}, t₁ < t' → 0 < k → k ≤ (h.leaderLog t₁).length →
      getTerm (h.leaderLog t₁) k = t₁ →
      ¬HasPrefix (h.leaderLog t') (h.leaderLog t₁) k →
      ¬HasPrefix (h'.leaderLog t') (h'.leaderLog t₁) k := by
    intro t₁ t' k hlt hk hkle hgt1 hnot hp2
    rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx₁, hsfx₁⟩
    rcases hext.2.2.2.2.2.1 t' with ⟨sfx', hsfx'⟩
    have hp12 : HasPrefix (h'.leaderLog t') (h.leaderLog t₁) k := by
      refine ⟨hp2.1, hkle, ?_⟩
      rw [hp2.2.2, ← hsfx₁, List.take_append_of_le_length hkle]
    by_cases hle' : k ≤ (h.leaderLog t').length
    · apply hnot
      refine ⟨hle', hkle, ?_⟩
      have hEq := hp12.2.2
      rw [← hsfx', List.take_append_of_le_length hle'] at hEq
      exact hEq
    · have hidx : k - 1 < k := by omega
      have hlt2 : k - 1 < (h'.leaderLog t').length := Nat.lt_of_lt_of_le hidx hp12.1
      have hterm2 := hnewTerm t' (k - 1) hlt2 (by omega)
      have htermEq := congrArg LogEntry.term (hasPrefix_getElem hp12 hidx)
      rw [hterm2, ← getTerm_of_pos_le hk hkle, hgt1] at htermEq
      omega
  obtain ⟨htMax', hvCur', hvNone', hvFut'⟩ :=
    term_votes_of_same_term_voted (s' := s') (h' := h') inv
    (fun i _ => by by_cases hEq : i = u <;> simp [s', hEq])
    (fun i _ => by by_cases hEq : i = u <;> simp [s', hEq]) rfl
  refine ⟨h', ?_, hext⟩
  refine
    { term_le_max := htMax'
      voted_cur := hvCur'
      voted_none := hvNone'
      voted_future := hvFut'
      voted_zero := inv.voted_zero
      voted_preElection := inv.voted_preElection
      votedBefore_eq := inv.votedBefore_eq
      cand_eq := fun i hi hc => by
        by_cases hEq : i = u
        · subst hEq; simp [s', hlead] at hc
        · simpa [s', Function.update_of_ne hEq] using
            inv.cand_eq i hi (by simpa [s', Function.update_of_ne hEq] using hc)
      cand_prop := fun t' c L hc => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inv.cand_prop t' c L hc
        exact ⟨h1, h2, h3, h4, h5, logMatchesLeader_of_histExtends h6 hext, h7⟩
      voterLog_ok := fun c hc hca v hv => by
        by_cases hEq : c = u
        · subst hEq; simp [s', hlead] at hca
        · simpa [s', Function.update_of_ne hEq] using
            inv.voterLog_ok c hc (by simpa [s', Function.update_of_ne hEq] using hca) v
              (by simpa [s', Function.update_of_ne hEq] using hv)
      elected_prop := fun t' c hel' => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, L, hL, hLp⟩ := inv.elected_prop t' c hel'
        refine ⟨h1, h2, h3, ?_, h5, h6, h7, L, hL, hLp.trans (hext.2.2.2.2.2.1 t')⟩
        by_cases hEq : c = u
        · subst hEq; simpa [s'] using h4
        · simpa [s', Function.update_of_ne hEq] using h4
      leader_eq := fun i hi hl => by
        by_cases hEq : i = u
        · subst hEq
          simp only [s', Function.update_self]
          refine ⟨hel, by simp only [h', newL, t, ↓reduceIte]; rw [hlogEq], fun j => ?_, hmi0,
            fun j hj => le_trans (hmiAck j hj) (hext.2.2.2.2.2.2 _ j)⟩
          have hj1 := (hnext j).1
          have hj2 := (hnext j).2
          exact ⟨hj1, by simp; omega⟩
        · simp only [s', Function.update_of_ne hEq] at hl ⊢
          obtain ⟨h1, h2, h3, h4, h5⟩ := inv.leader_eq i hi hl
          have hneT : (s.nodes i).currentTerm ≠ t := by
            intro hteq; rw [hteq, hel] at h1; exact hEq (Option.some.inj h1).symm
          refine ⟨h1, ?_, h3, h4, fun j hj => le_trans (h5 j hj) (hext.2.2.2.2.2.2 _ j)⟩
          simp only [h', hneT, ↓reduceIte]; exact h2
      leaderLog_prop := fun t' => by
        by_cases ht' : t' = t
        · subst ht'
          simp only [h', ↓reduceIte]
          refine ⟨fun hnone => by rw [hel] at hnone; simp at hnone,
            hnewL_mono, hnewL_match, hnewL_upper, fun c hc => ?_⟩
          rw [hel] at hc; cases hc; simp
        · simp only [h', ht', false_and, ↓reduceIte]
          obtain ⟨h1, h2, h3, h4, h5⟩ := inv.leaderLog_prop t'
          exact ⟨h1, h2, logMatchesLeader_of_histExtends h3 hext, h4, h5⟩
      node_log_prop := fun i hi => by
        by_cases hEq : i = u
        · subst hEq
          simp only [s', Function.update_self]
          have hEqNew : (s.nodes i).log ++ [e] = newL := by rw [hlogEq]
          rw [hEqNew]
          exact ⟨hnewL_mono, hnewL_match, hnewL_upper⟩
        · simp only [s', Function.update_of_ne hEq]
          obtain ⟨h1, h2, h3⟩ := inv.node_log_prop i hi
          exact ⟨h1, logMatchesLeader_of_histExtends h2 hext, h3⟩
      acked_prop := fun t' v ha => by
        by_cases hcond : t' = t ∧ v = u
        · rcases hcond with ⟨rfl, rfl⟩
          simp only [h', ↓reduceIte, s', Function.update_self]
          exact ⟨hu, by rw [hel]; simp, le_rfl, le_rfl⟩
        · simp only [h', hcond, ↓reduceIte] at ha ⊢
          obtain ⟨hv, h1, h2, h3⟩ := inv.acked_prop t' v ha
          refine ⟨hv, h1, ?_, ?_⟩
          · rcases hext.2.2.2.2.2.1 t' with ⟨sfx, hsfx⟩
            simp only [h'] at hsfx
            rw [← hsfx, List.length_append]; omega
          · by_cases hEq : v = u
            · subst hEq; simpa [s'] using h3
            · simpa [s', Function.update_of_ne hEq] using h3
      log_preserved := fun v hv t₁ k hk ha hkl hgt => by
        by_cases hcase : t₁ = t ∧ v = u
        · rcases hcase with ⟨rfl, rfl⟩
          left
          simp only [s', Function.update_self, h', ↓reduceIte] at hkl ⊢
          have hEqNew : (s.nodes v).log ++ [e] = newL := by rw [hlogEq]
          rw [hEqNew]
          exact hasPrefix_refl hkl
        · have ha1 : k ≤ h.ackedInTerm t₁ v := by simp only [h', hcase, ↓reduceIte] at ha; exact ha
          have hkl1 : k ≤ (h.leaderLog t₁).length :=
            le_trans ha1 (inv.acked_prop t₁ v (by omega)).2.2.1
          have hgt1 : getTerm (h.leaderLog t₁) k = t₁ := by
            rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx, hsfx⟩
            rw [getTerm_of_pos_le hk hkl] at hgt
            rw [getTerm_of_pos_le hk hkl1]
            have h1 : (h'.leaderLog t₁)[k - 1]'(by omega) = (h.leaderLog t₁)[k - 1]'(by omega) := by
              simp [← hsfx, List.getElem_append_left (by omega : k - 1 < (h.leaderLog t₁).length)]
            rw [← h1, hgt]
          rcases inv.log_preserved v hv t₁ k hk ha1 hkl1 hgt1 with hp | ⟨t', ht1', hle, hne, hnot⟩
          · left
            rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx, hsfx⟩
            rw [← hsfx]
            by_cases hEq : v = u
            · subst hEq
              simp only [s', Function.update_self]
              exact hasPrefix_append_right (hasPrefix_symm (hasPrefix_append_right
                (hasPrefix_symm hp)))
            · simp only [s', Function.update_of_ne hEq]
              exact hasPrefix_append_right hp
          · right
            refine ⟨t', ht1', ?_, hne, hnot_hasPref ht1' hk hkl1 hgt1 hnot⟩
            by_cases hEq : v = u
            · subst hEq; simpa [s'] using hle
            · simpa [s', Function.update_of_ne hEq] using hle
      preVote_ok := fun t₂ v c hvb t₁ hlt k hk ha hkl hgt => by
        have hnotCase : ¬(t₁ = t ∧ v = u) := by
          rintro ⟨rfl, rfl⟩
          obtain ⟨_, hvt⟩ := inv.votedBefore_eq t₂ v c hvb
          have hle := coreInv_voted_le_term inv hu hvt
          omega
        have ha1 : k ≤ h.ackedInTerm t₁ v := by
          simp only [h', hnotCase, ↓reduceIte] at ha; exact ha
        have hkl1 : k ≤ (h.leaderLog t₁).length :=
          le_trans ha1 (inv.acked_prop t₁ v (by omega)).2.2.1
        have hgt1 : getTerm (h.leaderLog t₁) k = t₁ := by
          rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx, hsfx⟩
          rw [getTerm_of_pos_le hk hkl] at hgt
          rw [getTerm_of_pos_le hk hkl1]
          have h1 : (h'.leaderLog t₁)[k - 1]'(by omega) = (h.leaderLog t₁)[k - 1]'(by omega) := by
            simp [← hsfx, List.getElem_append_left (by omega : k - 1 < (h.leaderLog t₁).length)]
          rw [← h1, hgt]
        rcases inv.preVote_ok t₂ v c hvb t₁ hlt k hk ha1 hkl1 hgt1 with
          ⟨L, hL, hup⟩ | ⟨t', ht1', ht2', hne, hnot⟩
        · exact Or.inl ⟨L, hL, hup⟩
        · exact Or.inr ⟨t', ht1', ht2', hne, hnot_hasPref ht1' hk hkl1 hgt1 hnot⟩
      net_valid := fun msg hmem => msgValid_of_histExtends (inv.net_valid msg hmem) hext
      reply_valid := fun i hi msg hrep => by
        by_cases hEq : i = u
        · subst hEq
          exact msgValid_of_histExtends (inv.reply_valid i hu msg (by simpa [s'] using hrep)) hext
        · exact msgValid_of_histExtends
            (inv.reply_valid i hi msg (by simpa [s', Function.update_of_ne hEq] using hrep)) hext }

private theorem coreInv_becomeLeader {cfg : RaftConfig} {s : GlobalState} {h : ProofHistory}
    (inv : CoreInv cfg s h) {u : ℕ} {msg : NetworkPayload} (hu : u < cfg.numberOfServers)
    (hcand : (s.nodes u).role = .candidate)
    (hvl_ok : ∀ v ∈ insert msg.senderID (s.nodes u).voterLog,
      v < cfg.numberOfServers ∧ h.votedIn (s.nodes u).currentTerm v = some u ∧
      (h.electedLeader (s.nodes u).currentTerm = none →
        h.votedBeforeElection (s.nodes u).currentTerm v u = true))
    (hmaj : majority cfg.numberOfServers ≤ (insert msg.senderID (s.nodes u).voterLog).card) :
    let vl := insert msg.senderID (s.nodes u).voterLog
    let s' : GlobalState :=
      { s with
        nodes := Function.update s.nodes u
          { s.nodes u with
            role := .leader
            voterLog := vl
            nextIndex := fun _ => (s.nodes u).log.length + 1
            matchIndex := fun _ => 0 }
        network := s.network.erase msg }
    ∃ h', CoreInv cfg s' h' ∧ HistExtends h h' := by
  intro vl s'
  let t0 := (s.nodes u).currentTerm
  have hvl_sub : vl ⊆ Finset.range cfg.numberOfServers :=
    fun v hv => Finset.mem_range.mpr (hvl_ok v hv).1
  obtain ⟨htpos, hcandL, hneSelf⟩ := inv.cand_eq u hu hcand
  obtain ⟨_, htm, _, _, hLmono, hLmatch, hLstrict⟩ := inv.cand_prop t0 u (s.nodes u).log hcandL
  have hnone_el : h.electedLeader t0 = none := by
    cases hEq : h.electedLeader t0 with
    | none => rfl
    | some c =>
      obtain ⟨_, _, _, _, hQsub, hQcard, hQvotes, _⟩ := inv.elected_prop t0 c hEq
      obtain ⟨v, hv⟩ := majority_inter_nonempty hQsub hvl_sub hQcard hmaj
      rw [Finset.mem_inter] at hv
      have h1 := (hQvotes v hv.1).1
      have h2 := (hvl_ok v hv.2).2.1
      rw [h1] at h2; cases h2
      exact (hneSelf hEq).elim
  have hll_nil : h.leaderLog t0 = [] := (inv.leaderLog_prop t0).1 hnone_el
  have hack_zero : h.ackedInTerm t0 u = 0 := by
    by_contra hne0
    exact (inv.acked_prop t0 u (by omega)).2.1 hnone_el
  let h' : ProofHistory :=
    { h with
      electedLeader := fun t' => if t' = t0 then some u else h.electedLeader t'
      electionQuorum := fun t' => if t' = t0 then vl else h.electionQuorum t'
      leaderLog := fun t' => if t' = t0 then (s.nodes u).log else h.leaderLog t'
      ackedInTerm := fun t' v =>
        if t' = t0 ∧ v = u then (s.nodes u).log.length else h.ackedInTerm t' v }
  have hext : HistExtends h h' := by
    refine ⟨fun _ _ _ x => x, fun _ _ _ x => x, fun _ _ _ x => x, ?_, ?_, ?_, ?_⟩
    · intro t' c hel; simp only [h']; split_ifs with ht'
      · subst ht'; rw [hnone_el] at hel; simp at hel
      · exact hel
    · intro t' hne; simp only [h']; split_ifs with ht'
      · subst ht'; exact (hne hnone_el).elim
      · rfl
    · intro t'; simp only [h']; split_ifs with ht'
      · subst ht'; rw [hll_nil]; exact List.nil_prefix
      · exact List.prefix_refl _
    · intro t' v; simp only [h']; split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩; rw [hack_zero]; exact Nat.zero_le _
      · exact le_rfl
  obtain ⟨htMax', hvCur', hvNone', hvFut'⟩ :=
    term_votes_of_same_term_voted (s' := s') (h' := h') inv
    (fun i _ => by by_cases hEq : i = u <;> simp [s', hEq])
    (fun i _ => by by_cases hEq : i = u <;> simp [s', hEq]) rfl
  refine ⟨h', ?_, hext⟩
  refine
    { term_le_max := htMax'
      voted_cur := hvCur'
      voted_none := hvNone'
      voted_future := hvFut'
      voted_zero := inv.voted_zero
      voted_preElection := fun t' v c hv hnone => by
        by_cases ht' : t' = t0
        · simp [h', ht'] at hnone
        · simp only [h', ht', ↓reduceIte] at hnone
          exact inv.voted_preElection t' v c hv hnone
      votedBefore_eq := inv.votedBefore_eq
      cand_eq := fun i hi hc => by
        by_cases hEq : i = u
        · subst hEq; simp [s'] at hc
        · simp only [s', Function.update_of_ne hEq] at hc ⊢
          obtain ⟨h1, h2, h3⟩ := inv.cand_eq i hi hc
          refine ⟨h1, h2, ?_⟩
          by_cases ht' : (s.nodes i).currentTerm = t0
          · simp only [h', ht', ↓reduceIte]
            intro he; exact hEq (Option.some.inj he).symm
          · simp only [h', ht', ↓reduceIte]; exact h3
      cand_prop := fun t' c L hc => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inv.cand_prop t' c L hc
        exact ⟨h1, h2, h3, h4, h5, logMatchesLeader_of_histExtends h6 hext, h7⟩
      voterLog_ok := fun c hc hca v hv => by
        by_cases hEq : c = u
        · subst hEq; simp [s'] at hca
        · simp only [s', Function.update_of_ne hEq] at hca hv ⊢
          obtain ⟨h1, h2, h3⟩ := inv.voterLog_ok c hc hca v hv
          refine ⟨h1, h2, fun hnone => ?_⟩
          by_cases ht' : (s.nodes c).currentTerm = t0
          · simp [h', ht'] at hnone
          · simp only [h', ht', ↓reduceIte] at hnone; exact h3 hnone
      elected_prop := fun t' c hel => by
        by_cases ht' : t' = t0
        · subst ht'
          simp only [h', ↓reduceIte] at hel ⊢
          cases hel
          simp only [s', Function.update_self]
          exact ⟨htpos, htm, hu, le_rfl, hvl_sub, hmaj,
            fun v hv => ⟨(hvl_ok v hv).2.1, (hvl_ok v hv).2.2 hnone_el⟩,
            (s.nodes u).log, hcandL, List.prefix_refl _⟩
        · simp only [h', ht', ↓reduceIte] at hel ⊢
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, L, hL, hLp⟩ := inv.elected_prop t' c hel
          refine ⟨h1, h2, h3, ?_, h5, h6, h7, L, hL, hLp⟩
          by_cases hEq : c = u
          · subst hEq; simpa [s'] using h4
          · simpa [s', Function.update_of_ne hEq] using h4
      leader_eq := fun i hi hl => by
        by_cases hEq : i = u
        · subst hEq
          simp only [s', Function.update_self, h', t0, ↓reduceIte]
          exact ⟨trivial, trivial, fun _ => ⟨by omega, le_rfl⟩, trivial,
            fun _ _ => Nat.zero_le _⟩
        · simp only [s', Function.update_of_ne hEq] at hl ⊢
          obtain ⟨h1, h2, h3, h4, h5⟩ := inv.leader_eq i hi hl
          have hneT : (s.nodes i).currentTerm ≠ t0 := fun he => by
            rw [he, hnone_el] at h1; simp at h1
          refine ⟨by simp only [h', hneT, ↓reduceIte]; exact h1,
            by simp only [h', hneT, ↓reduceIte]; exact h2, h3, h4,
            fun j hj => le_trans (h5 j hj) (hext.2.2.2.2.2.2 _ j)⟩
      leaderLog_prop := fun t' => by
        by_cases ht' : t' = t0
        · subst ht'
          simp only [h', ↓reduceIte]
          refine ⟨fun hnone => by simp at hnone, hLmono,
            logMatchesLeader_of_histExtends hLmatch hext,
            fun e he => le_of_lt (hLstrict e he), fun c hc => ?_⟩
          cases hc; simp
        · simp only [h', ht', false_and, ↓reduceIte]
          obtain ⟨h1, h2, h3, h4, h5⟩ := inv.leaderLog_prop t'
          exact ⟨h1, h2, logMatchesLeader_of_histExtends h3 hext, h4, h5⟩
      node_log_prop := fun i hi => by
        by_cases hEq : i = u
        · subst hEq
          obtain ⟨h1, h2, h3⟩ := inv.node_log_prop i hu
          simpa [s'] using (⟨h1, logMatchesLeader_of_histExtends h2 hext, h3⟩ : _ ∧ _ ∧ _)
        · obtain ⟨h1, h2, h3⟩ := inv.node_log_prop i hi
          simpa [s', Function.update_of_ne hEq] using
            (⟨h1, logMatchesLeader_of_histExtends h2 hext, h3⟩ : _ ∧ _ ∧ _)
      acked_prop := fun t' v ha => by
        by_cases hcond : t' = t0 ∧ v = u
        · rcases hcond with ⟨rfl, rfl⟩
          simp only [h', ↓reduceIte, s', Function.update_self]
          exact ⟨hu, by simp, le_rfl, le_rfl⟩
        · simp only [h', hcond, ↓reduceIte] at ha ⊢
          obtain ⟨hv, h1, h2, h3⟩ := inv.acked_prop t' v ha
          have hneT : t' ≠ t0 := fun he => h1 (he ▸ hnone_el)
          simp only [hneT, ↓reduceIte]
          refine ⟨hv, h1, h2, ?_⟩
          by_cases hEq : v = u
          · subst hEq; simpa [s'] using h3
          · simpa [s', Function.update_of_ne hEq] using h3
      log_preserved := fun v hv t₁ k hk ha hkl hgt => by
        by_cases ht1 : t₁ = t0
        · subst ht1
          simp only [h', ↓reduceIte] at hkl hgt
          rw [getTerm_of_pos_le hk hkl] at hgt
          have := hLstrict _ (List.getElem_mem (by omega : k - 1 < (s.nodes u).log.length))
          omega
        · simp only [h', ht1, false_and, ↓reduceIte] at ha hkl hgt ⊢
          rcases inv.log_preserved v hv t₁ k hk ha hkl hgt with hp | ⟨t', ht1', hle, hne, hnot⟩
          · left
            by_cases hEq : v = u
            · subst hEq; simpa [s'] using hp
            · simpa [s', Function.update_of_ne hEq] using hp
          · right
            have hneT' : t' ≠ t0 := fun he => hne (he ▸ hnone_el)
            refine ⟨t', ht1', ?_, by simp only [hneT', ↓reduceIte]; exact hne,
              by simp only [hneT', ↓reduceIte]; exact hnot⟩
            by_cases hEq : v = u
            · subst hEq; simpa [s'] using hle
            · simpa [s', Function.update_of_ne hEq] using hle
      preVote_ok := fun t₂ v c hvb t₁ hlt k hk ha hkl hgt => by
        by_cases ht1 : t₁ = t0
        · subst ht1
          simp only [h', ↓reduceIte] at hkl hgt
          rw [getTerm_of_pos_le hk hkl] at hgt
          have := hLstrict _ (List.getElem_mem (by omega : k - 1 < (s.nodes u).log.length))
          omega
        · simp only [h', ht1, false_and, ↓reduceIte] at ha hkl hgt
          rcases inv.preVote_ok t₂ v c hvb t₁ hlt k hk ha hkl hgt with
            ⟨L, hL, hup⟩ | ⟨t', ht1', ht2', hne, hnot⟩
          · exact Or.inl ⟨L, hL, hup⟩
          · have hneT' : t' ≠ t0 := fun he => hne (he ▸ hnone_el)
            exact Or.inr ⟨t', ht1', ht2', by simp only [h', hneT', ↓reduceIte]; exact hne,
              by simp only [h', hneT', ht1, ↓reduceIte]; exact hnot⟩
      net_valid := fun m hm =>
        msgValid_of_histExtends (inv.net_valid m (Finset.mem_of_mem_erase hm)) hext
      reply_valid := fun i hi m hrep => by
        by_cases hEq : i = u
        · subst hEq
          exact msgValid_of_histExtends (inv.reply_valid i hu m (by simpa [s'] using hrep)) hext
        · exact msgValid_of_histExtends
            (inv.reply_valid i hi m (by simpa [s', Function.update_of_ne hEq] using hrep)) hext }

private theorem coreInv_receiveAppendEntriesRequest {cfg : RaftConfig} {s : GlobalState}
    {h : ProofHistory} (inv : CoreInv cfg s h) {u : ℕ} {msg : NetworkPayload}
    {t prevIdx prevTerm leaderCommit : ℕ} {entries : LogType}
    (hu : u < cfg.numberOfServers) (hmem : msg ∈ s.network) (hrec : msg.receiverID = u)
    (hrpc : msg.rpc = .appendEntriesRequest t prevIdx prevTerm entries leaderCommit)
    (hge : (s.nodes u).currentTerm ≤ t) :
    let s' : GlobalState :=
      { s with
        nodes := Function.update s.nodes u
          (handleAppendEntriesRequest u (s.nodes u) msg.senderID t prevIdx prevTerm
            entries leaderCommit)
        network := s.network.erase msg }
    ∃ h', CoreInv cfg s' h' ∧ HistExtends h h' := by
  intro s'
  have hmv := inv.net_valid msg hmem
  rcases hmv with ⟨hsender, _, hneSR, htm, hbody⟩
  rw [hrpc] at hbody htm
  simp only [RPC.term_appendEntriesRequest] at htm
  rcases hbody with ⟨_, hel, hlen, hpt, hent, _⟩
  let stepDown := decide ((s.nodes u).currentTerm < t)
  let ok := logOK (s.nodes u).log prevIdx prevTerm
  let newLog := if ok then reconcileLog (s.nodes u).log prevIdx entries else (s.nodes u).log
  let newMatch := prevIdx + entries.length
  let newCI := if ok then max (s.nodes u).commitIndex (min leaderCommit newMatch)
    else (s.nodes u).commitIndex
  let resp := if ok then RPC.appendEntriesResponse t true newMatch
    else RPC.appendEntriesResponse t false 0
  have hnodeEq : handleAppendEntriesRequest u (s.nodes u) msg.senderID t prevIdx prevTerm
      entries leaderCommit =
      { s.nodes u with
        role := .follower
        currentTerm := t
        votedFor := if stepDown then none else (s.nodes u).votedFor
        voterLog := if stepDown then ∅ else (s.nodes u).voterLog
        log := newLog
        commitIndex := newCI
        replyToBeSent := some ⟨u, resp, msg.senderID⟩ } :=
    handleAppendEntriesRequest_eq ..
  let h' : ProofHistory :=
    { h with
      ackedInTerm := fun t' v =>
        if ok = true ∧ t' = t ∧ v = u then max (h.ackedInTerm t u) newMatch
        else h.ackedInTerm t' v }
  have hext : HistExtends h h' := by
    refine ⟨fun _ _ _ x => x, fun _ _ _ x => x, fun _ _ _ x => x, fun _ _ x => x,
      fun _ _ => rfl, fun _ => List.prefix_refl _, fun t' v => ?_⟩
    simp only [h']; split_ifs with hcond
    · rcases hcond with ⟨_, rfl, rfl⟩; exact le_max_left _ _
    · exact le_rfl
  obtain ⟨hlogMono, hlogMatch, hlogUpper⟩ := inv.node_log_prop u hu
  obtain ⟨_, hleadMono, hleadMatch, hleadUpper, _⟩ := inv.leaderLog_prop t
  have hnewLogProps : LogTermMono newLog ∧ LogMatchesLeader newLog h ∧ LogUpperTerm newLog t ∧
      (ok = true → HasPrefix newLog (h.leaderLog t) newMatch ∧
        ∀ l₁ k, HasPrefix (s.nodes u).log l₁ k → HasPrefix (h.leaderLog t) l₁ k →
          HasPrefix newLog l₁ k) := by
    by_cases hok : ok = true
    · simp only [newLog, hok, ↓reduceIte]
      have hrp := reconcileLog_props hlogMono hlogMatch (logUpperTerm_mono hlogUpper hge)
        hleadMono hleadMatch hleadUpper hlen hpt hent hok
      exact ⟨hrp.1, hrp.2.1, hrp.2.2.1, fun _ => ⟨hrp.2.2.2.1, hrp.2.2.2.2⟩⟩
    · have hokF : ok = false := Bool.eq_false_iff.mpr hok
      simp only [newLog, hokF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hlogMono, hlogMatch, logUpperTerm_mono hlogUpper hge, fun h => by simp at h⟩
  refine ⟨h', ?_, hext⟩
  refine
    { term_le_max := fun i hi => by
        by_cases hEq : i = u
        · subst hEq; simp only [s', Function.update_self, hnodeEq]; exact htm
        · simpa [s', Function.update_of_ne hEq] using inv.term_le_max i hi
      voted_cur := fun i hi c hc => by
        by_cases hEq : i = u
        · subst hEq
          simp only [s', Function.update_self, hnodeEq] at hc ⊢
          by_cases hsd : (s.nodes i).currentTerm < t
          · simp [stepDown, hsd] at hc
          · have hteq : t = (s.nodes i).currentTerm := by omega
            simp only [stepDown, hsd, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
            rw [hteq]; exact inv.voted_cur i hu c hc
        · simpa [s', Function.update_of_ne hEq] using
            inv.voted_cur i hi c (by simpa [s', Function.update_of_ne hEq] using hc)
      voted_none := fun i hi hn => by
        by_cases hEq : i = u
        · subst hEq
          simp only [s', Function.update_self, hnodeEq] at hn ⊢
          by_cases hsd : (s.nodes i).currentTerm < t
          · exact inv.voted_future i hu t hsd
          · have hteq : t = (s.nodes i).currentTerm := by omega
            simp only [stepDown, hsd, decide_false, Bool.false_eq_true, ↓reduceIte] at hn
            rw [hteq]; exact inv.voted_none i hu hn
        · simpa [s', Function.update_of_ne hEq] using
            inv.voted_none i hi (by simpa [s', Function.update_of_ne hEq] using hn)
      voted_future := fun i hi t' ht' => by
        by_cases hEq : i = u
        · subst hEq
          simp only [s', Function.update_self, hnodeEq] at ht'
          exact inv.voted_future i hu t' (by omega)
        · exact inv.voted_future i hi t' (by simpa [s', Function.update_of_ne hEq] using ht')
      voted_zero := inv.voted_zero
      voted_preElection := inv.voted_preElection
      votedBefore_eq := inv.votedBefore_eq
      cand_eq := fun i hi hcand => by
        by_cases hEq : i = u
        · subst hEq; simp [s', hnodeEq] at hcand
        · simpa [s', Function.update_of_ne hEq] using
            inv.cand_eq i hi (by simpa [s', Function.update_of_ne hEq] using hcand)
      cand_prop := inv.cand_prop
      voterLog_ok := fun c hc hcand v hv => by
        by_cases hEq : c = u
        · subst hEq; simp [s', hnodeEq] at hcand
        · simpa [s', Function.update_of_ne hEq] using
            inv.voterLog_ok c hc (by simpa [s', Function.update_of_ne hEq] using hcand) v
              (by simpa [s', Function.update_of_ne hEq] using hv)
      elected_prop := fun t' c hel' => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := inv.elected_prop t' c hel'
        refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
        by_cases hEq : c = u
        · subst hEq; simp only [s', Function.update_self, hnodeEq]; omega
        · simpa [s', Function.update_of_ne hEq] using h4
      leader_eq := fun i hi hl => by
        by_cases hEq : i = u
        · subst hEq; simp [s', hnodeEq] at hl
        · simp only [s', Function.update_of_ne hEq] at hl ⊢
          obtain ⟨h1, h2, h3, h4, h5⟩ := inv.leader_eq i hi hl
          exact ⟨h1, h2, h3, h4, fun j hj => le_trans (h5 j hj) (hext.2.2.2.2.2.2 _ j)⟩
      leaderLog_prop := fun t' => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := inv.leaderLog_prop t'
        refine ⟨h1, h2, h3, h4, fun c hc => ?_⟩
        simp only [h']; split_ifs with hcond
        · rcases hcond with ⟨_, rfl, rfl⟩
          rw [hel] at hc; cases hc
          exact (hneSR hrec.symm).elim
        · exact h5 c hc
      node_log_prop := fun i hi => by
        by_cases hEq : i = u
        · subst hEq
          simp only [s', Function.update_self, hnodeEq]
          exact ⟨hnewLogProps.1, hnewLogProps.2.1, hnewLogProps.2.2.1⟩
        · obtain ⟨h1, h2, h3⟩ := inv.node_log_prop i hi
          simpa [s', Function.update_of_ne hEq] using
            ⟨h1, logMatchesLeader_of_histExtends h2 hext, h3⟩
      acked_prop := fun t' v ha => by
        by_cases hcond : ok = true ∧ t' = t ∧ v = u
        · rcases hcond with ⟨hok, rfl, rfl⟩
          simp only [h', hok, and_self, ↓reduceIte, s', Function.update_self, hnodeEq]
          refine ⟨hu, by rw [hel]; simp, ?_, le_rfl⟩
          apply max_le _ hlen
          by_cases h0 : h.ackedInTerm t' v = 0
          · rw [h0]; exact Nat.zero_le _
          · exact (inv.acked_prop t' v (by omega)).2.2.1
        · simp only [h', hcond, ↓reduceIte] at ha ⊢
          obtain ⟨hv, h1, h2, h3⟩ := inv.acked_prop t' v ha
          refine ⟨hv, h1, h2, ?_⟩
          by_cases hEq : v = u
          · subst hEq; simp only [s', Function.update_self, hnodeEq]; omega
          · simpa [s', Function.update_of_ne hEq] using h3
      log_preserved := fun v hv t₁ k hk ha hkl hgt => by
        by_cases hEq : v = u
        · subst hEq
          simp only [s', Function.update_self, hnodeEq]
          by_cases hok : ok = true
          · obtain ⟨hprefNew, hpresNew⟩ := hnewLogProps.2.2.2 hok
            by_cases ht1 : t₁ = t
            · subst ht1
              left
              simp only [h', hok, and_self, ↓reduceIte] at ha
              rcases le_max_iff.mp ha with ha1 | ha2
              · rcases inv.log_preserved v hu t₁ k hk ha1 hkl hgt with
                  hp | ⟨t', ht', hle, _, _⟩
                · exact hpresNew (h.leaderLog t₁) k hp (hasPrefix_refl hkl)
                · omega
              · exact hasPrefix_mono ha2 hprefNew
            · have ha1 : k ≤ h.ackedInTerm t₁ v := by
                simp only [h', ht1, false_and, and_false, ↓reduceIte] at ha; exact ha
              have ht1_le : t₁ ≤ (s.nodes v).currentTerm :=
                (inv.acked_prop t₁ v (by omega)).2.2.2
              rcases inv.log_preserved v hu t₁ k hk ha1 hkl hgt with
                hp | ⟨t', ht1', hle, hne, hnot⟩
              · classical
                by_cases hpLead : HasPrefix (h.leaderLog t) (h.leaderLog t₁) k
                · exact Or.inl (hpresNew (h.leaderLog t₁) k hp hpLead)
                · exact Or.inr ⟨t, by omega, le_rfl, by rw [hel]; simp, hpLead⟩
              · exact Or.inr ⟨t', ht1', by omega, hne, hnot⟩
          · have hokF : ok = false := Bool.eq_false_iff.mpr hok
            have ha1 : k ≤ h.ackedInTerm t₁ v := by
              simp only [h', hokF, Bool.false_eq_true, false_and, ↓reduceIte] at ha; exact ha
            simp only [newLog, hokF, Bool.false_eq_true, ↓reduceIte]
            rcases inv.log_preserved v hu t₁ k hk ha1 hkl hgt with
              hp | ⟨t', ht1', hle, hne, hnot⟩
            · exact Or.inl hp
            · exact Or.inr ⟨t', ht1', by omega, hne, hnot⟩
        · have ha1 : k ≤ h.ackedInTerm t₁ v := by
            have hnotC : ¬(ok = true ∧ t₁ = t ∧ v = u) := fun hc => hEq hc.2.2
            simp only [h', hnotC, ↓reduceIte] at ha; exact ha
          simpa [s', Function.update_of_ne hEq] using inv.log_preserved v hv t₁ k hk ha1 hkl hgt
      preVote_ok := fun t₂ v c hvb t₁ hlt k hk ha hkl hgt => by
        have hnotC : ¬(ok = true ∧ t₁ = t ∧ v = u) := by
          rintro ⟨_, rfl, rfl⟩
          obtain ⟨_, hvt⟩ := inv.votedBefore_eq t₂ v c hvb
          have hle := coreInv_voted_le_term inv hu hvt
          omega
        have ha1 : k ≤ h.ackedInTerm t₁ v := by
          simp only [h', hnotC, ↓reduceIte] at ha; exact ha
        exact inv.preVote_ok t₂ v c hvb t₁ hlt k hk ha1 hkl hgt
      net_valid := fun m hm =>
        msgValid_of_histExtends (inv.net_valid m (Finset.mem_of_mem_erase hm)) hext
      reply_valid := fun i hi m hrep => by
        by_cases hEq : i = u
        · subst hEq
          simp only [s', Function.update_self, hnodeEq] at hrep
          cases hrep
          by_cases hok : ok = true
          · simp only [resp, hok, ↓reduceIte]
            exact ⟨hu, hsender, (hrec ▸ hneSR).symm, by simpa using htm,
              fun _ => by simp [h', hok]⟩
          · have hokF : ok = false := Bool.eq_false_iff.mpr hok
            simp only [resp, hokF, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hu, hsender, (hrec ▸ hneSR).symm, by simpa using htm, fun h => by simp at h⟩
        · exact msgValid_of_histExtends
            (inv.reply_valid i hi m (by simpa [s', Function.update_of_ne hEq] using hrep)) hext }

/-! ## Master Single-Step `CoreInv` Preservation -/

/-- Every `RaftStep` transition preserves `CoreInv` and extends `ProofHistory`. -/
theorem coreInv_step {cfg : RaftConfig} {s s' : GlobalState} {a : Action}
    {h : ProofHistory} (inv : CoreInv cfg s h) (hstep : RaftStep cfg s a s') :
    ∃ h', CoreInv cfg s' h' ∧ HistExtends h h' := by
  cases hstep with
  | @timeout u hu _ _ hterm =>
    let t := (s.nodes u).currentTerm + 1
    have hnone_v : h.votedIn t u = none := inv.voted_future u hu t (by omega)
    have hnone_c : h.candLog t u = none := by
      cases hEq : h.candLog t u with
      | none => rfl
      | some L =>
        have hv := (inv.cand_prop t u L hEq).2.2.2.1
        rw [hnone_v] at hv; simp at hv
    have hne_el : h.electedLeader t ≠ some u := by
      intro hEq; have := (inv.elected_prop t u hEq).2.2.2.1; omega
    refine ⟨_, coreInv_update_vote inv hu (by omega) (by omega) hnone_v (addCand := true)
      rfl (by omega) rfl rfl ?_ ?_ ?_ ?_ ?_ (fun _ hm => hm) (fun _ hr => by simp at hr)⟩
    · intro _; refine ⟨rfl, hnone_c, fun e he => ?_⟩
      have := (inv.node_log_prop u hu).2.2 e he; omega
    · intro _; exact ⟨Or.inl rfl, hne_el⟩
    · intro _ v hv
      rw [Finset.mem_singleton] at hv; subst hv
      exact ⟨hu, Or.inl ⟨rfl, rfl⟩, fun _ => Or.inl ⟨rfl, rfl⟩⟩
    · intro hl; simp at hl
    · intro _ t₁ hlt k hk ha hkl hgt
      rcases inv.log_preserved u hu t₁ k hk ha hkl hgt with hp | ⟨t', ht1', hle, hne, hnot⟩
      · left
        refine ⟨(s.nodes u).log, by simp, ?_⟩
        have hidx : k - 1 < (s.nodes u).log.length := by have := hp.1; omega
        have ht_k : ((s.nodes u).log[k - 1]'hidx).term = t₁ := by
          rw [congrArg LogEntry.term (hasPrefix_getElem hp (by omega)),
            ← getTerm_of_pos_le hk hkl, hgt]
        have hle_last : t₁ ≤ lastTerm (s.nodes u).log := by
          rw [← ht_k]; exact logTermMono_lastTerm_ge (inv.node_log_prop u hu).1 hidx
        by_cases heq1 : lastTerm (s.nodes u).log = t₁
        · exact Or.inr ⟨heq1, hp.1⟩
        · exact Or.inl (by omega)
      · exact Or.inr ⟨t', ht1', by omega, hne, hnot⟩
  | @sendReply u msg hu _ hrep _ =>
    refine ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
      (inv.voted_cur u hu) (inv.voted_none u hu) (inv.cand_eq u hu)
      (inv.voterLog_ok u hu) (inv.leader_eq u hu) ?_ (fun _ hr => by simp at hr),
      histExtends_refl h⟩
    intro m hm; rw [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact inv.reply_valid u hu m hrep
    · exact inv.net_valid m hm
  | @sendRequestVoteSet u hu hcand _ _ =>
    refine ⟨h, { inv with net_valid := ?_ }, histExtends_refl h⟩
    intro m hm; rw [Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact inv.net_valid m hm
    · rw [mem_createRequestVoteSet_iff] at hm
      rcases hm with ⟨r, hr, hne, _, rfl⟩
      obtain ⟨htpos, hcandL, _⟩ := inv.cand_eq u hu hcand
      exact ⟨hu, hr, hne.symm, by simpa using inv.term_le_max u hu, htpos,
        (s.nodes u).log, hcandL, rfl, rfl⟩
  | @clientCommand u hu hlead _ _ => exact coreInv_clientCommand inv hu hlead
  | @sendAppendEntriesSet u hu hlead _ _ =>
    refine ⟨h, { inv with net_valid := ?_ }, histExtends_refl h⟩
    intro m hm; rw [Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact inv.net_valid m hm
    · rw [mem_createAppendEntriesSet_iff] at hm
      rcases hm with ⟨r, hr, hne, rfl⟩
      obtain ⟨hel, hlogEq, hnext, _, _⟩ := inv.leader_eq u hu hlead
      obtain ⟨htpos, htm, _, _, _, _, _, _⟩ := inv.elected_prop _ u hel
      obtain ⟨hn1, hn2⟩ := hnext r
      rw [createAppendEntriesMsg_eq]
      set L := (s.nodes u).log
      set ni := (s.nodes u).nextIndex r
      have hSlice :
          (ni - 1 + (slice L (ni - 1) (min L.length ni)).length = min L.length ni) ∧
          (slice L (ni - 1) (min L.length ni) = [] ∨
            ∃ e, slice L (ni - 1) (min L.length ni) = [e] ∧ L[ni - 1]? = some e) := by
        by_cases hle : ni ≤ L.length
        · have hlt : ni - 1 < L.length := by omega
          have hEqSlice : slice L (ni - 1) (min L.length ni) = [L[ni - 1]'hlt] := by
            rw [Nat.min_eq_right hle]
            have hadd : ni = (ni - 1) + 1 := by omega
            calc slice L (ni - 1) ni = slice L (ni - 1) ((ni - 1) + 1) := by rw [← hadd]
              _ = [L[ni - 1]'hlt] := slice_singleton_of_lt hlt
          rw [hEqSlice, Nat.min_eq_right hle]
          exact ⟨by simp; omega, Or.inr ⟨L[ni - 1]'hlt, rfl, List.getElem?_eq_getElem hlt⟩⟩
        · have hni : ni = L.length + 1 := by omega
          have hEqSlice : slice L (ni - 1) (min L.length ni) = [] := by
            rw [hni, Nat.min_eq_left (by omega), show L.length + 1 - 1 = L.length by omega]
            exact slice_eq_nil_of_le le_rfl
          rw [hEqSlice, hni, Nat.min_eq_left (by omega)]
          exact ⟨by simp, Or.inl rfl⟩
      refine ⟨hu, hr, hne.symm, by simpa using htm, htpos, hel, ?_, ?_, ?_, ?_⟩
      · rw [← hlogEq, hSlice.1]; exact Nat.min_le_left _ _
      · intro hpos; rw [← hlogEq]; split_ifs <;> omega
      · rw [← hlogEq]; exact hSlice.2
      · rw [hSlice.1]; exact Nat.min_le_left _ _
  | @advanceCommitIndex u hu _ _ _ =>
    exact ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
      (inv.voted_cur u hu) (inv.voted_none u hu) (inv.cand_eq u hu)
      (inv.voterLog_ok u hu) (inv.leader_eq u hu) inv.net_valid (inv.reply_valid u hu),
      histExtends_refl h⟩
  | @receiveStale _ _ _ _ _ _ _ _ =>
    exact ⟨h, { inv with net_valid := fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm) },
      histExtends_refl h⟩
  | @receiveRequestVoteHigher u msg t endIdx endTerm hu _ _ hmem hrec hrpc hgt =>
    obtain ⟨hsender, _, hneSR, htm, hbody⟩ := inv.net_valid msg hmem
    rw [hrpc] at hbody htm; simp only [RPC.term_requestVoteRequest] at htm
    rcases hbody with ⟨htpos, cLog, hcandL, rfl, rfl⟩
    have hnone_v : h.votedIn t u = none := inv.voted_future u hu t hgt
    have hnodeEq := handleRequestVoteHigher_eq u (s.nodes u) msg.senderID t cLog.length
      (lastTerm cLog)
    by_cases hg : logUpToDate (s.nodes u).log cLog.length (lastTerm cLog) = true
    · refine ⟨_, coreInv_update_vote inv hu htpos htm hnone_v (cand := msg.senderID)
        (addCand := false) (by simp [hnodeEq]) (by omega) (by simp [hnodeEq])
        (by simp [hnodeEq, hg]) (by simp) (by simp [hnodeEq]) (by simp [hnodeEq])
        (by simp [hnodeEq]) ?_ (fun _ hm => Finset.mem_of_mem_erase hm) ?_⟩
      · intro _ t₁ hlt k hk ha hkl hgt1
        rcases inv.log_preserved u hu t₁ k hk ha hkl hgt1 with hp | ⟨t', ht1', hle, hne, hnot⟩
        · exact Or.inl ⟨cLog, by simpa using hcandL,
            logUpToDate_implies_cond (inv.node_log_prop u hu).1 hp hgt1 hk hg⟩
        · exact Or.inr ⟨t', ht1', by omega, hne, hnot⟩
      · intro m hr
        simp only [hnodeEq, hg] at hr; cases hr
        exact ⟨hu, hsender, (hrec ▸ hneSR).symm, by simpa using htm,
          fun _ => ⟨by simp, fun hn => by dsimp only at hn; simp [hn]⟩⟩
    · have hgF : logUpToDate (s.nodes u).log cLog.length (lastTerm cLog) = false :=
        Bool.eq_false_iff.mpr hg
      refine ⟨h, coreInv_update_node_same_hist inv hu (by simpa [hnodeEq] using htm)
        (by simp only [hnodeEq]; omega) (by simp [hnodeEq])
        (by simp [hnodeEq, hgF]) (by simp [hnodeEq, hgF, hnone_v])
        (by simp [hnodeEq]) (by simp [hnodeEq]) (by simp [hnodeEq])
        (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm)) ?_, histExtends_refl h⟩
      intro m hr; simp only [hnodeEq, hgF] at hr; cases hr
      exact ⟨hu, hsender, (hrec ▸ hneSR).symm, by simpa using htm, fun h => by simp at h⟩
  | @receiveRequestVoteSame u msg t endIdx endTerm hu _ _ hmem hrec hrpc heq =>
    subst heq
    obtain ⟨hsender, _, hneSR, htm, hbody⟩ := inv.net_valid msg hmem
    rw [hrpc] at hbody htm; simp only [RPC.term_requestVoteRequest] at htm
    rcases hbody with ⟨htpos, cLog, hcandL, rfl, rfl⟩
    let granted := logUpToDate (s.nodes u).log cLog.length (lastTerm cLog) &&
      decide ((s.nodes u).votedFor = none ∨ (s.nodes u).votedFor = some msg.senderID)
    have hnodeEq := handleRequestVoteSame_eq u (s.nodes u) msg.senderID (s.nodes u).currentTerm
      cLog.length (lastTerm cLog)
    by_cases hg : granted = true
    · have hsim : handleRequestVoteSame u (s.nodes u) msg.senderID (s.nodes u).currentTerm
          cLog.length (lastTerm cLog) =
          { s.nodes u with
            votedFor := some msg.senderID
            replyToBeSent := some ⟨u, .requestVoteResponse (s.nodes u).currentTerm true,
              msg.senderID⟩ } := by
        rw [hnodeEq]; change { s.nodes u with
          votedFor := if granted = true then some msg.senderID else (s.nodes u).votedFor
          replyToBeSent := some ⟨u, .requestVoteResponse (s.nodes u).currentTerm granted,
            msg.senderID⟩ } = _
        simp only [hg, ↓reduceIte]
      rw [hsim]
      have hgParts : logUpToDate (s.nodes u).log cLog.length (lastTerm cLog) = true ∧
          ((s.nodes u).votedFor = none ∨ (s.nodes u).votedFor = some msg.senderID) := by
        simpa [granted, Bool.and_eq_true, decide_eq_true_eq] using hg
      rcases hgParts.2 with hvNone | hvSame
      · have hnone_v : h.votedIn (s.nodes u).currentTerm u = none := inv.voted_none u hu hvNone
        refine ⟨_, coreInv_update_vote inv hu htpos htm hnone_v (cand := msg.senderID)
          (addCand := false) rfl le_rfl rfl rfl (by simp)
          (fun hca => by
            obtain ⟨_, hcl, hnel⟩ := inv.cand_eq u hu hca
            exact ⟨Or.inr hcl, hnel⟩)
          (fun hca v hv => by
            obtain ⟨h1, h2, h3⟩ := inv.voterLog_ok u hu hca v hv
            exact ⟨h1, Or.inr h2, fun hn => Or.inr (h3 hn)⟩)
          (inv.leader_eq u hu)
          ?_ (fun _ hm => Finset.mem_of_mem_erase hm) ?_⟩
        · intro hnone t₁ hlt k hk ha hkl hgt1
          rcases inv.log_preserved u hu t₁ k hk ha hkl hgt1 with hp | ⟨t', ht1', hle, hne, hnot⟩
          · exact Or.inl ⟨cLog, by simpa using hcandL,
              logUpToDate_implies_cond (inv.node_log_prop u hu).1 hp hgt1 hk hgParts.1⟩
          · have hneT : t' ≠ (s.nodes u).currentTerm := fun he => hne (he ▸ hnone)
            exact Or.inr ⟨t', ht1', by omega, hne, hnot⟩
        · intro m hr; cases hr
          exact ⟨hu, hsender, (hrec ▸ hneSR).symm, by simpa using htm,
            fun _ => ⟨by simp, fun hn => by dsimp only at hn; simp [hn]⟩⟩
      · refine ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
          (fun c hc => by cases hc; exact inv.voted_cur u hu msg.senderID hvSame)
          (by simp) (inv.cand_eq u hu) (inv.voterLog_ok u hu) (inv.leader_eq u hu)
          (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm)) ?_, histExtends_refl h⟩
        intro m hr; cases hr
        have hvIn := inv.voted_cur u hu msg.senderID hvSame
        exact ⟨hu, hsender, (hrec ▸ hneSR).symm, by simpa using htm,
          fun _ => ⟨hvIn, inv.voted_preElection _ u msg.senderID hvIn⟩⟩
    · have hgF : granted = false := Bool.eq_false_iff.mpr hg
      have hsim : handleRequestVoteSame u (s.nodes u) msg.senderID (s.nodes u).currentTerm
          cLog.length (lastTerm cLog) =
          { s.nodes u with
            replyToBeSent := some ⟨u, .requestVoteResponse (s.nodes u).currentTerm false,
              msg.senderID⟩ } := by
        rw [hnodeEq]; change { s.nodes u with
          votedFor := if granted = true then some msg.senderID else (s.nodes u).votedFor
          replyToBeSent := some ⟨u, .requestVoteResponse (s.nodes u).currentTerm granted,
            msg.senderID⟩ } = _
        simp only [hgF, Bool.false_eq_true, ↓reduceIte]
      rw [hsim]
      refine ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
        (inv.voted_cur u hu) (inv.voted_none u hu) (inv.cand_eq u hu)
        (inv.voterLog_ok u hu) (inv.leader_eq u hu)
        (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm)) ?_, histExtends_refl h⟩
      intro m hr; cases hr
      exact ⟨hu, hsender, (hrec ▸ hneSR).symm, by simpa using htm, fun h => by simp at h⟩
  | @receiveRequestVoteResponse u msg t granted hu _ _ hmem hrec hrpc hge =>
    obtain ⟨hsender, _, _, htm, hbody⟩ := inv.net_valid msg hmem
    rw [hrpc] at hbody htm; simp only [RPC.term_requestVoteResponse] at htm
    have hnodeEq := handleRequestVoteResponse_eq cfg (s.nodes u) msg.senderID t granted
    by_cases hlt : (s.nodes u).currentTerm < t
    · have hnone_v : h.votedIn t u = none := inv.voted_future u hu t hlt
      exact ⟨h, coreInv_update_node_same_hist inv hu
        (by simp only [hnodeEq, hlt, ↓reduceIte]; exact htm)
        (by simp only [hnodeEq, hlt, ↓reduceIte]; omega)
        (by simp [hnodeEq, hlt]) (by simp [hnodeEq, hlt])
        (by simp [hnodeEq, hlt, hnone_v]) (by simp [hnodeEq, hlt])
        (by simp [hnodeEq, hlt]) (by simp [hnodeEq, hlt])
        (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm))
        (fun m hr => inv.reply_valid u hu m (by simpa [hnodeEq, hlt] using hr)),
        histExtends_refl h⟩
    · have hteq : t = (s.nodes u).currentTerm := by omega
      subst hteq
      by_cases hcg : (s.nodes u).role = .candidate ∧ granted = true
      · rcases hcg with ⟨hcand, rfl⟩
        obtain ⟨hvotS, hpreS⟩ := hbody rfl
        rw [hrec] at hvotS hpreS
        let vl := insert msg.senderID (s.nodes u).voterLog
        have hvl_ok : ∀ v ∈ vl, v < cfg.numberOfServers ∧
            h.votedIn (s.nodes u).currentTerm v = some u ∧
            (h.electedLeader (s.nodes u).currentTerm = none →
              h.votedBeforeElection (s.nodes u).currentTerm v u = true) := by
          intro v hv; rw [Finset.mem_insert] at hv
          rcases hv with rfl | hv
          · exact ⟨hsender, hvotS, hpreS⟩
          · exact inv.voterLog_ok u hu hcand v hv
        by_cases hmaj : majority cfg.numberOfServers ≤ vl.card
        · have hsim : handleRequestVoteResponse cfg (s.nodes u) msg.senderID
              (s.nodes u).currentTerm true =
              { s.nodes u with
                role := .leader, voterLog := vl
                nextIndex := fun _ => (s.nodes u).log.length + 1
                matchIndex := fun _ => 0 } := by
            simp only [hnodeEq, hlt, ↓reduceIte, hcand, and_self, vl, hmaj]
          rw [hsim]
          exact coreInv_becomeLeader inv hu hcand hvl_ok hmaj
        · have hsim : handleRequestVoteResponse cfg (s.nodes u) msg.senderID
              (s.nodes u).currentTerm true = { s.nodes u with voterLog := vl } := by
            simp only [hnodeEq, hlt, ↓reduceIte, hcand, and_self, vl, hmaj]
          rw [hsim]
          exact ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
            (inv.voted_cur u hu) (inv.voted_none u hu) (inv.cand_eq u hu)
            (fun _ => hvl_ok) (inv.leader_eq u hu)
            (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm)) (inv.reply_valid u hu),
            histExtends_refl h⟩
      · have hsim : handleRequestVoteResponse cfg (s.nodes u) msg.senderID
            (s.nodes u).currentTerm granted = s.nodes u := by
          simp only [hnodeEq, hlt, hcg, ↓reduceIte]
        rw [hsim]
        exact ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
          (inv.voted_cur u hu) (inv.voted_none u hu) (inv.cand_eq u hu)
          (inv.voterLog_ok u hu) (inv.leader_eq u hu)
          (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm)) (inv.reply_valid u hu),
          histExtends_refl h⟩
  | @receiveAppendEntriesRequest u msg t prevIdx prevTerm leaderCommit entries hu _ _
      hmem hrec hrpc hge =>
    exact coreInv_receiveAppendEntriesRequest inv hu hmem hrec hrpc hge
  | @receiveAppendEntriesResponse u msg t matchIdx success hu _ _ hmem hrec hrpc hge =>
    obtain ⟨hsender, _, hneSR, htm, hbody⟩ := inv.net_valid msg hmem
    rw [hrpc] at hbody htm; simp only [RPC.term_appendEntriesResponse] at htm
    have hnodeEq := handleAppendEntriesResponse_eq (s.nodes u) msg.senderID t success matchIdx
    by_cases hlt : (s.nodes u).currentTerm < t
    · have hnone_v : h.votedIn t u = none := inv.voted_future u hu t hlt
      exact ⟨h, coreInv_update_node_same_hist inv hu
        (by simp only [hnodeEq, hlt, ↓reduceIte]; exact htm)
        (by simp only [hnodeEq, hlt, ↓reduceIte]; omega)
        (by simp [hnodeEq, hlt]) (by simp [hnodeEq, hlt])
        (by simp [hnodeEq, hlt, hnone_v]) (by simp [hnodeEq, hlt])
        (by simp [hnodeEq, hlt]) (by simp [hnodeEq, hlt])
        (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm))
        (fun m hr => inv.reply_valid u hu m (by simpa [hnodeEq, hlt] using hr)),
        histExtends_refl h⟩
    · have hteq : t = (s.nodes u).currentTerm := by omega
      subst hteq
      by_cases hl : (s.nodes u).role = .leader
      · obtain ⟨hel, hlogEq, hnext, hmi0, hmiAck⟩ := inv.leader_eq u hu hl
        cases success with
        | true =>
          have hmAck : matchIdx ≤ h.ackedInTerm (s.nodes u).currentTerm msg.senderID := hbody rfl
          have hmLen : matchIdx ≤ (s.nodes u).log.length := by
            rw [hlogEq]
            by_cases hm0 : matchIdx = 0
            · omega
            · exact le_trans hmAck (inv.acked_prop _ msg.senderID (by omega)).2.2.1
          have hsim : handleAppendEntriesResponse (s.nodes u) msg.senderID
              (s.nodes u).currentTerm true matchIdx =
              { s.nodes u with
                nextIndex := Function.update (s.nodes u).nextIndex msg.senderID
                  (max ((s.nodes u).nextIndex msg.senderID) (matchIdx + 1))
                matchIndex := Function.update (s.nodes u).matchIndex msg.senderID
                  (max ((s.nodes u).matchIndex msg.senderID) matchIdx) } := by
            simp only [hnodeEq, hlt, hl, ↓reduceIte]
          rw [hsim]
          refine ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
            (inv.voted_cur u hu) (inv.voted_none u hu) (by simp [hl]) (by simp [hl]) ?_
            (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm)) (inv.reply_valid u hu),
            histExtends_refl h⟩
          intro _
          refine ⟨hel, hlogEq, fun j => ?_, ?_, fun j hj => ?_⟩
          · by_cases hjEq : j = msg.senderID
            · subst hjEq; simp only [Function.update_self]
              exact ⟨le_trans (hnext msg.senderID).1 (le_max_left _ _),
                max_le (hnext msg.senderID).2 (by omega)⟩
            · simp only [Function.update_of_ne hjEq]; exact hnext j
          · dsimp only; rw [Function.update_of_ne (by rw [← hrec]; exact hneSR.symm)]; exact hmi0
          · by_cases hjEq : j = msg.senderID
            · subst hjEq; simp only [Function.update_self]
              exact max_le (hmiAck msg.senderID hsender) hmAck
            · simp only [Function.update_of_ne hjEq]; exact hmiAck j hj
        | false =>
          have hsim : handleAppendEntriesResponse (s.nodes u) msg.senderID
              (s.nodes u).currentTerm false matchIdx =
              { s.nodes u with
                nextIndex := Function.update (s.nodes u).nextIndex msg.senderID
                  (max 1 ((s.nodes u).nextIndex msg.senderID - 1)) } := by
            simp only [hnodeEq, hlt, hl, Bool.false_eq_true, ↓reduceIte]
          rw [hsim]
          refine ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
            (inv.voted_cur u hu) (inv.voted_none u hu) (by simp [hl]) (by simp [hl]) ?_
            (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm)) (inv.reply_valid u hu),
            histExtends_refl h⟩
          intro _
          refine ⟨hel, hlogEq, fun j => ?_, hmi0, hmiAck⟩
          by_cases hjEq : j = msg.senderID
          · subst hjEq; simp only [Function.update_self]; have := (hnext msg.senderID).2; omega
          · simp only [Function.update_of_ne hjEq]; exact hnext j
      · have hsim : handleAppendEntriesResponse (s.nodes u) msg.senderID
            (s.nodes u).currentTerm success matchIdx = s.nodes u := by
          simp only [hnodeEq, hlt, hl, ↓reduceIte]
        rw [hsim]
        exact ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
          (inv.voted_cur u hu) (inv.voted_none u hu) (inv.cand_eq u hu)
          (inv.voterLog_ok u hu) (inv.leader_eq u hu)
          (fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm)) (inv.reply_valid u hu),
          histExtends_refl h⟩
  | @crash u _ hu _ =>
    exact ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
      (inv.voted_cur u hu) (inv.voted_none u hu) (by simp) (by simp) (by simp)
      inv.net_valid (inv.reply_valid u hu), histExtends_refl h⟩
  | @resume u _ hu _ =>
    exact ⟨h, coreInv_update_node_same_hist inv hu (inv.term_le_max u hu) le_rfl rfl
      (inv.voted_cur u hu) (inv.voted_none u hu) (by simp) (by simp) (by simp)
      inv.net_valid (fun _ hr => by simp at hr), histExtends_refl h⟩
  | @lose _ _ _ =>
    exact ⟨h, { inv with net_valid := fun m hm => inv.net_valid m (Finset.mem_of_mem_erase hm) },
      histExtends_refl h⟩
  | exposeLeader _ _ => exact ⟨h, inv, histExtends_refl h⟩
  | exposeLog _ _ => exact ⟨h, inv, histExtends_refl h⟩
  | exposeLogLeader _ _ => exact ⟨h, inv, histExtends_refl h⟩

end Papers.arxiv_2403_18916
