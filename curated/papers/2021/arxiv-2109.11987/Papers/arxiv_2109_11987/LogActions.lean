module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Schultz, Ian Dardik, Stavros
   Tripakis, "Formal Verification of a Distributed Dynamic Reconfiguration Protocol",
   arXiv:2109.11987, https://arxiv.org/abs/2109.11987, DOI:
   https://doi.org/10.1145/3497775.3503688. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11987.Invariant

/-!
# Consecution Proofs for Log and Commitment Actions

Preservation of the election/configuration sub-invariant `IndE1` (Section 4.3) and the full
inductive invariant `MRRInd` (Lemma 1b, `eq:ind:consecution`, Section 5.1) across the four log
and commitment actions: `ClientRequest`, `GetEntries`, `RollbackEntries`, and `CommitEntry`.

## Main results

* `Papers.arxiv_2109_11987.indE1_of_nonlog_eq`: `IndE1` depends only on the configuration and
  election fields, so it is immediately preserved by all four log/commit actions.
* `Papers.arxiv_2109_11987.mrrInd_clientRequest`, `mrrInd_getEntries`,
  `mrrInd_rollbackEntries`, `mrrInd_commitEntry`: Full `MRRInd` consecution for the four
  log/commit actions.
-/

public section

namespace Papers.arxiv_2109_11987

section NonLogCongruence

variable {Server : Type*}

/-- Any transition leaving `currentTerm`, `state`, `config`, `configVersion`, and `configTerm`
unchanged preserves `IndE1`. -/
theorem indE1_of_nonlog_eq {st st' : State Server} (hE1 : IndE1 st)
    (hterm : st'.currentTerm = st.currentTerm) (hstate : st'.state = st.state)
    (hcfg : st'.config = st.config) (hver : st'.configVersion = st.configVersion)
    (hct : st'.configTerm = st.configTerm) : IndE1 st' where
  election_safety := hE1.election_safety.congr hstate hterm
  primary_config_term_eq_current_term := by
    rw [primaryConfigTermEqualToCurrentTerm_iff]
    intro s hs
    rw [hstate] at hs
    rw [hct, hterm]
    exact primaryConfigTermEqualToCurrentTerm_iff.mp hE1.primary_config_term_eq_current_term s hs
  config_version_and_term_unique := hE1.config_version_and_term_unique.congr hcfg hver hct
  primary_in_term_contains_newest_config_of_term := by
    rw [primaryInTermContainsNewestConfigOfTerm_iff]
    intro p s hp hct'
    rw [hstate] at hp
    rw [hct, hterm] at hct'
    rw [hver]
    exact primaryInTermContainsNewestConfigOfTerm_iff.mp
      hE1.primary_in_term_contains_newest_config_of_term p s hp hct'
  active_configs_overlap := by
    rw [activeConfigsOverlap_iff]
    intro s t hs ht
    have hs' := (mem_activeConfigSet_congr hcfg.symm hver.symm hct.symm).mpr hs
    have ht' := (mem_activeConfigSet_congr hcfg.symm hver.symm hct.symm).mpr ht
    rw [hcfg]
    exact activeConfigsOverlap_iff.mp hE1.active_configs_overlap s t hs' ht'
  active_configs_safe_at_terms := by
    rw [activeConfigsSafeAtTerms_iff]
    intro s t ht Q hQ
    have ht' := (mem_activeConfigSet_congr hcfg.symm hver.symm hct.symm).mpr ht
    rw [hcfg] at hQ
    rw [hct, hterm]
    exact activeConfigsSafeAtTerms_iff.mp hE1.active_configs_safe_at_terms s t ht' Q hQ

/-- Any transition leaving `currentTerm`, `state`, `config`, and `configTerm` unchanged preserves
`NewerConfigsDisableCommitsInOlderTerm`. -/
private lemma newerConfigsDisable_of_nonlog_eq {st st' : State Server}
    (h : NewerConfigsDisableCommitsInOlderTerm st)
    (hterm : st'.currentTerm = st.currentTerm) (hstate : st'.state = st.state)
    (hcfg : st'.config = st.config) (hct : st'.configTerm = st.configTerm) :
    NewerConfigsDisableCommitsInOlderTerm st' := by
  rw [newerConfigsDisableCommitsInOlderTerm_iff]
  intro s t Q hQ ht hlt
  rw [hcfg] at hQ
  rw [hstate] at ht
  rw [hterm, hct] at hlt
  rw [hterm]
  exact newerConfigsDisableCommitsInOlderTerm_iff.mp h s t Q hQ ht hlt

/-- Any transition leaving `committed`, `config`, `configVersion`, and `configTerm` unchanged and
preserving `InLog` on committed entries preserves `ActiveConfigsOverlapWithCommittedEntry`. -/
private lemma activeConfigsOverlapWithCommittedEntry_of_preserve {st st' : State Server}
    (h : ActiveConfigsOverlapWithCommittedEntry st)
    (hcomm : st'.committed = st.committed) (hcfg : st'.config = st.config)
    (hver : st'.configVersion = st.configVersion) (hct : st'.configTerm = st.configTerm)
    (hpres : ∀ c ∈ st.committed, ∀ n : Server,
      InLog st c.index c.entryTerm n → InLog st' c.index c.entryTerm n) :
    ActiveConfigsOverlapWithCommittedEntry st' := by
  rw [activeConfigsOverlapWithCommittedEntry_iff]
  intro c hc u hu Q hQ
  rw [hcomm] at hc
  have hact_eq : ActiveConfigSet st' = ActiveConfigSet st :=
    activeConfigSet_congr hcfg hver hct
  rw [hact_eq] at hu
  rw [hcfg] at hQ
  obtain ⟨n, hnQ, hin⟩ := activeConfigsOverlapWithCommittedEntry_iff.mp h c hc u hu Q hQ
  exact ⟨n, hnQ, hpres c hc n hin⟩

/-- Helper assembling `MRRInd st'` for transitions that modify only `log`. -/
private lemma mrrInd_of_log_only {st st' : State Server} (hInd : MRRInd st)
    (hcomm : st'.committed = st.committed) (hterm : st'.currentTerm = st.currentTerm)
    (hstate : st'.state = st.state) (hcfg : st'.config = st.config)
    (hver : st'.configVersion = st.configVersion) (hct : st'.configTerm = st.configTerm)
    (hLogCfg : LogEntryInTermImpliesConfigInTerm st')
    (hPrimEntries : PrimaryHasEntriesItCreated st')
    (hLogMatch : LogMatching st')
    (hPrimTerm : PrimaryTermAtLeastAsLargeAsLogTerms st')
    (hMono : TermsOfEntriesGrowMonotonically st')
    (hUnif : UniformLogEntriesInTerm st')
    (hLC : LeaderCompleteness st')
    (hLogsLater : LogsLaterThanCommittedMustHaveCommitted st')
    (hActComm : ActiveConfigsOverlapWithCommittedEntry st') : MRRInd st' :=
  MRRInd.ofIndE1 (indE1_of_nonlog_eq hInd.toIndE1 hterm hstate hcfg hver hct)
    hLogCfg hPrimEntries hLogMatch hPrimTerm hMono hUnif
    (hInd.committed_entry_indexes_are_non_zero.congr hcomm)
    (hInd.committed_term_matches_entry.congr hcomm)
    hLC hLogsLater hActComm
    (newerConfigsDisable_of_nonlog_eq hInd.newer_configs_disable_commits_in_older_term
      hterm hstate hcfg hct)
    (hInd.configs_non_empty.congr hcfg)

end NonLogCongruence

section LogActionConsecution

variable {Server : Type*} [DecidableEq Server]

/-! ### `ClientRequest(p)` -/

/-- `MRRInd` is preserved by `ClientRequest(p)`. -/
theorem mrrInd_clientRequest {st st' : State Server} {p : Server}
    (hInd : MRRInd st) (hact : ClientRequest p st st') : MRRInd st' := by
  obtain ⟨hprim, hst'⟩ := clientRequest_iff.mp hact
  have hlog_p : st'.log p = st.log p ++ [st.currentTerm p] := by
    rw [hst']; simp only [Function.update_self]
  have hlog_ne : ∀ u : Server, u ≠ p → st'.log u = st.log u := by
    intro u hup
    rw [hst']; simp only [Function.update_of_ne hup]
  have hin_mono : ∀ u : Server, ∀ i t : ℕ, InLog st i t u → InLog st' i t u := by
    intro u i t hin
    by_cases hup : u = p
    · subst hup; exact inLog_of_append hlog_p hin
    · exact (inLog_congr_log (hlog_ne u hup).symm).mp hin
  refine mrrInd_of_log_only hInd (by rw [hst']) (by rw [hst']) (by rw [hst'])
    (by rw [hst']) (by rw [hst']) (by rw [hst']) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [logEntryInTermImpliesConfigInTerm_iff]
    intro u termVal hmem
    have hle_cfg :=
      logEntryInTermImpliesConfigInTerm_iff.mp hInd.log_entry_in_term_implies_config_in_term
    by_cases hup : u = p
    · subst hup
      rw [hlog_p, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hold | rfl
      · obtain ⟨w, hw⟩ := hle_cfg u termVal hold
        exact ⟨w, by rw [hst']; exact hw⟩
      · refine ⟨u, ?_⟩
        have hct :=
          primaryConfigTermEqualToCurrentTerm_iff.mp
            hInd.primary_config_term_eq_current_term u hprim
        rw [hst', hct]
    · rw [hlog_ne u hup] at hmem
      obtain ⟨w, hw⟩ := hle_cfg u termVal hmem
      exact ⟨w, by rw [hst']; exact hw⟩
  · rw [primaryHasEntriesItCreated_iff]
    intro q u hq i hin
    have hph := primaryHasEntriesItCreated_iff.mp hInd.primary_has_entries_it_created
    rw [hst'] at hq
    have hterm_q : st'.currentTerm q = st.currentTerm q := by rw [hst']
    rw [hterm_q] at hin ⊢
    by_cases hup : u = p
    · subst hup
      rcases inLog_append_cases hlog_p hin with hold | ⟨hi, hteq⟩
      · exact hin_mono q i (st.currentTerm q) (hph q u hq i hold)
      · have hqu : q = u := electionSafety_iff.mp hInd.election_safety q u hq hprim hteq
        subst hqu
        exact hin
    · have hin' := (inLog_congr_log (hlog_ne u hup)).mp hin
      exact hin_mono q i (st.currentTerm q) (hph q u hq i hin')
  · rw [logMatching_iff]
    intro u v i termVal hu hv
    have hlm := logMatching_iff.mp hInd.log_matching
    have hph := primaryHasEntriesItCreated_iff.mp hInd.primary_has_entries_it_created
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases hup : u = p
      · subst hup
        have hvp : v ≠ u := fun h ↦ huv h.symm
        have hv_old := (inLog_congr_log (hlog_ne v hvp)).mp hv
        rcases inLog_append_cases hlog_p hu with hu_old | ⟨hi, hteq⟩
        · have hle : i ≤ (st.log u).length := inLog_le_length hu_old
          rw [hlog_p, hlog_ne v hvp, List.take_append_of_le_length hle]
          exact hlm u v i termVal hu_old hv_old
        · subst hteq
          have hin_u := hph u v hprim i hv_old
          have hle := inLog_le_length hin_u
          omega
      · by_cases hvp : v = p
        · subst hvp
          have hu_old := (inLog_congr_log (hlog_ne u hup)).mp hu
          rcases inLog_append_cases hlog_p hv with hv_old | ⟨hi, hteq⟩
          · have hle : i ≤ (st.log v).length := inLog_le_length hv_old
            rw [hlog_ne u hup, hlog_p, List.take_append_of_le_length hle]
            exact hlm u v i termVal hu_old hv_old
          · subst hteq
            have hin_v := hph v u hprim i hu_old
            have hle := inLog_le_length hin_v
            omega
        · have hu_old := (inLog_congr_log (hlog_ne u hup)).mp hu
          have hv_old := (inLog_congr_log (hlog_ne v hvp)).mp hv
          rw [hlog_ne u hup, hlog_ne v hvp]
          exact hlm u v i termVal hu_old hv_old
  · rw [primaryTermAtLeastAsLargeAsLogTerms_iff]
    intro q hq termVal hmem
    have hpt :=
      primaryTermAtLeastAsLargeAsLogTerms_iff.mp hInd.primary_term_at_least_as_large_as_log_terms
    rw [hst'] at hq
    have hterm_q : st'.currentTerm q = st.currentTerm q := by rw [hst']
    rw [hterm_q]
    by_cases hqp : q = p
    · subst hqp
      rw [hlog_p, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hold | rfl
      · exact hpt q hq termVal hold
      · exact le_rfl
    · rw [hlog_ne q hqp] at hmem
      exact hpt q hq termVal hmem
  · rw [termsOfEntriesGrowMonotonically_iff]
    intro u
    have hmono := termsOfEntriesGrowMonotonically_iff.mp hInd.terms_of_entries_grow_monotonically
    by_cases hup : u = p
    · subst hup
      rw [hlog_p, List.pairwise_append]
      refine ⟨hmono u, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact primaryTermAtLeastAsLargeAsLogTerms_iff.mp
        hInd.primary_term_at_least_as_large_as_log_terms u hprim a ha
    · rw [hlog_ne u hup]
      exact hmono u
  · rw [uniformLogEntriesInTerm_iff]
    intro u v i j termVal hu hv hij
    have hph := primaryHasEntriesItCreated_iff.mp hInd.primary_has_entries_it_created
    have hunif := uniformLogEntriesInTerm_iff.mp hInd.uniform_log_entries_in_term
    have hcases : ∀ w : Server, ∀ k : ℕ, InLog st' k termVal w →
        InLog st k termVal w ∨
          (w = p ∧ k = (st.log p).length + 1 ∧ termVal = st.currentTerm p) := by
      intro w k hwk
      by_cases hwp : w = p
      · subst hwp
        rcases inLog_append_cases hlog_p hwk with hold | ⟨hk, ht⟩
        · exact Or.inl hold
        · exact Or.inr ⟨rfl, hk, ht⟩
      · exact Or.inl ((inLog_congr_log (hlog_ne w hwp)).mp hwk)
    rcases hcases u i hu with hu_old | ⟨rfl, rfl, rfl⟩
    · rcases hcases v j hv with hv_old | ⟨rfl, _, rfl⟩
      · exact hin_mono v i termVal (hunif u v i j termVal hu_old hv_old hij)
      · exact hin_mono v i (st.currentTerm v) (hph v u hprim i hu_old)
    · rcases hcases v j hv with hv_old | ⟨rfl, hj, _⟩
      · have hin_u := hph u v hprim j hv_old
        have hle := inLog_le_length hin_u
        omega
      · exact hj ▸ hv
  · rw [leaderCompleteness_iff]
    intro q c hc hq hlt
    rw [hst'] at hc hq hlt
    exact hin_mono q c.index c.entryTerm
      (leaderCompleteness_iff.mp hInd.leader_completeness q c hc hq hlt)
  · rw [logsLaterThanCommittedMustHaveCommitted_iff]
    intro u c hc hex
    have hlat :=
      logsLaterThanCommittedMustHaveCommitted_iff.mp
        hInd.logs_later_than_committed_must_have_committed
    rw [hst'] at hc
    by_cases hup : u = p
    · subst hup
      obtain ⟨termVal, hmem, hlt⟩ := hex
      rw [hlog_p, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hold | rfl
      · exact hin_mono u c.index c.entryTerm (hlat u c hc ⟨termVal, hold, hlt⟩)
      · exact hin_mono u c.index c.entryTerm
          (leaderCompleteness_iff.mp hInd.leader_completeness u c hc hprim hlt)
    · rw [hlog_ne u hup] at hex
      exact hin_mono u c.index c.entryTerm (hlat u c hc hex)
  · exact activeConfigsOverlapWithCommittedEntry_of_preserve
      hInd.active_configs_overlap_with_committed_entry
      (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
      (fun c _ n hin ↦ hin_mono n c.index c.entryTerm hin)

/-! ### `GetEntries(s, t)` -/

/-- `MRRInd` is preserved by `GetEntries(s, t)`. -/
theorem mrrInd_getEntries {st st' : State Server} {s t : Server}
    (hInd : MRRInd st) (hact : GetEntries s t st st') : MRRInd st' := by
  obtain ⟨hs_sec, hlen_lt, _, e, he, hst'⟩ := getEntries_iff.mp hact
  have hlog_s : st'.log s = st.log s ++ [e] := by
    rw [hst']; simp only [Function.update_self]
  have hlog_ne : ∀ u : Server, u ≠ s → st'.log u = st.log u := by
    intro u hus
    rw [hst']; simp only [Function.update_of_ne hus]
  have htake_s : st'.log s = (st.log t).take ((st.log s).length + 1) :=
    logMatching_getEntries_prefix hInd.log_matching hact
  have hpre_s : st'.log s <+: st.log t := by
    rw [htake_s]
    exact List.take_prefix _ _
  have hin_mono : ∀ u : Server, ∀ i termVal : ℕ, InLog st i termVal u → InLog st' i termVal u := by
    intro u i termVal hin
    by_cases hus : u = s
    · subst hus; exact inLog_of_append hlog_s hin
    · exact (inLog_congr_log (hlog_ne u hus).symm).mp hin
  have hin_to_old : ∀ u : Server, ∀ i termVal : ℕ, InLog st' i termVal u →
      ∃ w : Server, InLog st i termVal w ∧ (st'.log u).take i = (st.log w).take i := by
    intro u i termVal hu
    by_cases hus : u = s
    · subst hus
      have hin_t : InLog st i termVal t := inLog_of_prefix hpre_s hu
      have hle_s : i ≤ (st.log u).length + 1 := by
        have hle := inLog_le_length hu
        rw [hlog_s, List.length_append, List.length_singleton] at hle
        exact hle
      refine ⟨t, hin_t, ?_⟩
      rw [htake_s, List.take_take, Nat.min_eq_left hle_s]
    · refine ⟨u, (inLog_congr_log (hlog_ne u hus)).mp hu, ?_⟩
      rw [hlog_ne u hus]
  refine mrrInd_of_log_only hInd (by rw [hst']) (by rw [hst']) (by rw [hst'])
    (by rw [hst']) (by rw [hst']) (by rw [hst']) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [logEntryInTermImpliesConfigInTerm_iff]
    intro u termVal hmem
    have hle_cfg :=
      logEntryInTermImpliesConfigInTerm_iff.mp hInd.log_entry_in_term_implies_config_in_term
    by_cases hus : u = s
    · subst hus
      have hmem_t : termVal ∈ st.log t := List.IsPrefix.subset hpre_s hmem
      obtain ⟨w, hw⟩ := hle_cfg t termVal hmem_t
      exact ⟨w, by rw [hst']; exact hw⟩
    · rw [hlog_ne u hus] at hmem
      obtain ⟨w, hw⟩ := hle_cfg u termVal hmem
      exact ⟨w, by rw [hst']; exact hw⟩
  · rw [primaryHasEntriesItCreated_iff]
    intro p u hp i hin
    rw [hst'] at hp
    have hterm_p : st'.currentTerm p = st.currentTerm p := by rw [hst']
    rw [hterm_p] at hin ⊢
    obtain ⟨w, hw, _⟩ := hin_to_old u i (st.currentTerm p) hin
    exact hin_mono p i (st.currentTerm p)
      (primaryHasEntriesItCreated_iff.mp hInd.primary_has_entries_it_created p w hp i hw)
  · rw [logMatching_iff]
    intro u v i termVal hu hv
    obtain ⟨wu, hwu, htake_u⟩ := hin_to_old u i termVal hu
    obtain ⟨wv, hwv, htake_v⟩ := hin_to_old v i termVal hv
    rw [htake_u, htake_v]
    exact logMatching_iff.mp hInd.log_matching wu wv i termVal hwu hwv
  · rw [primaryTermAtLeastAsLargeAsLogTerms_iff]
    intro p hp termVal hmem
    rw [hst'] at hp
    have hps : p ≠ s := by
      intro heq; rw [heq, hs_sec] at hp; cases hp
    rw [hlog_ne p hps] at hmem
    have hterm_p : st'.currentTerm p = st.currentTerm p := by rw [hst']
    rw [hterm_p]
    exact primaryTermAtLeastAsLargeAsLogTerms_iff.mp
      hInd.primary_term_at_least_as_large_as_log_terms p hp termVal hmem
  · rw [termsOfEntriesGrowMonotonically_iff]
    intro u
    have hmono := termsOfEntriesGrowMonotonically_iff.mp hInd.terms_of_entries_grow_monotonically
    by_cases hus : u = s
    · subst hus
      exact (hmono t).sublist hpre_s.sublist
    · rw [hlog_ne u hus]
      exact hmono u
  · rw [uniformLogEntriesInTerm_iff]
    intro u v i j termVal hu hv hij
    have hunif := uniformLogEntriesInTerm_iff.mp hInd.uniform_log_entries_in_term
    obtain ⟨wu, hwu, _⟩ := hin_to_old u i termVal hu
    by_cases hvs : v = s
    · subst hvs
      have hj_le : j ≤ (st'.log v).length := inLog_le_length hv
      have hv_t : InLog st j termVal t := inLog_of_prefix hpre_s hv
      have hin_t : InLog st i termVal t := hunif wu t i j termVal hwu hv_t hij
      exact inLog_of_prefix_le hpre_s hin_t (le_trans hij hj_le)
    · have hv_old := (inLog_congr_log (hlog_ne v hvs)).mp hv
      exact hin_mono v i termVal (hunif wu v i j termVal hwu hv_old hij)
  · rw [leaderCompleteness_iff]
    intro p c hc hp hlt
    rw [hst'] at hc hp hlt
    exact hin_mono p c.index c.entryTerm
      (leaderCompleteness_iff.mp hInd.leader_completeness p c hc hp hlt)
  · rw [logsLaterThanCommittedMustHaveCommitted_iff]
    intro u c hc hex
    have hlat :=
      logsLaterThanCommittedMustHaveCommitted_iff.mp
        hInd.logs_later_than_committed_must_have_committed
    rw [hst'] at hc
    by_cases hus : u = s
    · subst hus
      obtain ⟨termVal, hmem, hlt⟩ := hex
      rw [hlog_s, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hold | heq_e
      · exact hin_mono u c.index c.entryTerm (hlat u c hc ⟨termVal, hold, hlt⟩)
      · rw [heq_e] at hlt
        have he_mem : e ∈ st.log t := List.mem_of_getElem? he
        have hin_t : InLog st c.index c.entryTerm t := hlat t c hc ⟨e, he_mem, hlt⟩
        have hct_eq : c.entryTerm = c.commitTerm :=
          committedTermMatchesEntry_iff.mp hInd.committed_term_matches_entry c hc
        obtain ⟨hlt_idx, heq_c⟩ := inLog_getElem hin_t
        have hget_e : (st.log t)[(st.log u).length]'hlen_lt = e := by
          have h1 := List.getElem?_eq_getElem hlen_lt
          exact Option.some.inj (h1.symm.trans he)
        have hidx_lt : c.index - 1 < (st.log u).length := by
          by_contra hge
          have hle_e := pairwise_getElem_le
            (termsOfEntriesGrowMonotonically_iff.mp hInd.terms_of_entries_grow_monotonically t)
            hlen_lt hlt_idx (by omega)
          rw [hget_e, heq_c, hct_eq] at hle_e
          omega
        have hc_le_s' : c.index ≤ (st'.log u).length := by
          rw [hlog_s, List.length_append, List.length_singleton]
          have hpos_c := inLog_pos hin_t
          omega
        exact inLog_of_prefix_le hpre_s hin_t hc_le_s'
    · rw [hlog_ne u hus] at hex
      exact hin_mono u c.index c.entryTerm (hlat u c hc hex)
  · exact activeConfigsOverlapWithCommittedEntry_of_preserve
      hInd.active_configs_overlap_with_committed_entry
      (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
      (fun c _ n hin ↦ hin_mono n c.index c.entryTerm hin)

/-! ### `RollbackEntries(s, t)` -/

/-- `MRRInd` is preserved by `RollbackEntries(s, t)`. -/
theorem mrrInd_rollbackEntries {st st' : State Server} {s t : Server}
    (hInd : MRRInd st) (hact : RollbackEntries s t st st') : MRRInd st' := by
  obtain ⟨hs_sec, _, _, _, hst'⟩ := rollbackEntries_iff.mp hact
  have hlog_s : st'.log s = (st.log s).dropLast := by
    rw [hst']; simp only [Function.update_self]
  have hlog_ne : ∀ u : Server, u ≠ s → st'.log u = st.log u := by
    intro u hus
    rw [hst']; simp only [Function.update_of_ne hus]
  have hpre : ∀ u : Server, st'.log u <+: st.log u := by
    intro u
    by_cases hus : u = s
    · subst hus; rw [hlog_s]; exact List.dropLast_prefix _
    · rw [hlog_ne u hus]
  have htake_eq : ∀ u : Server, ∀ i termVal : ℕ, InLog st' i termVal u →
      (st'.log u).take i = (st.log u).take i := by
    intro u i termVal hu
    have hle := inLog_le_length hu
    obtain ⟨r, hr⟩ := hpre u
    rw [← hr, List.take_append_of_le_length hle]
  refine mrrInd_of_log_only hInd (by rw [hst']) (by rw [hst']) (by rw [hst'])
    (by rw [hst']) (by rw [hst']) (by rw [hst']) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [logEntryInTermImpliesConfigInTerm_iff]
    intro u termVal hmem
    have hmem_old : termVal ∈ st.log u := (hpre u).subset hmem
    obtain ⟨w, hw⟩ :=
      logEntryInTermImpliesConfigInTerm_iff.mp
        hInd.log_entry_in_term_implies_config_in_term u termVal hmem_old
    exact ⟨w, by rw [hst']; exact hw⟩
  · rw [primaryHasEntriesItCreated_iff]
    intro p u hp i hin
    rw [hst'] at hp
    have hps : p ≠ s := by
      intro heq; rw [heq, hs_sec] at hp; cases hp
    have hterm_p : st'.currentTerm p = st.currentTerm p := by rw [hst']
    rw [hterm_p] at hin ⊢
    have hin_old : InLog st i (st.currentTerm p) u := inLog_of_prefix (hpre u) hin
    exact (inLog_congr_log (hlog_ne p hps).symm).mp
      (primaryHasEntriesItCreated_iff.mp hInd.primary_has_entries_it_created p u hp i hin_old)
  · rw [logMatching_iff]
    intro u v i termVal hu hv
    rw [htake_eq u i termVal hu, htake_eq v i termVal hv]
    exact logMatching_iff.mp hInd.log_matching u v i termVal
      (inLog_of_prefix (hpre u) hu) (inLog_of_prefix (hpre v) hv)
  · rw [primaryTermAtLeastAsLargeAsLogTerms_iff]
    intro p hp termVal hmem
    rw [hst'] at hp
    have hterm_p : st'.currentTerm p = st.currentTerm p := by rw [hst']
    rw [hterm_p]
    exact primaryTermAtLeastAsLargeAsLogTerms_iff.mp
      hInd.primary_term_at_least_as_large_as_log_terms p hp termVal ((hpre p).subset hmem)
  · rw [termsOfEntriesGrowMonotonically_iff]
    intro u
    exact (termsOfEntriesGrowMonotonically_iff.mp
      hInd.terms_of_entries_grow_monotonically u).sublist (hpre u).sublist
  · rw [uniformLogEntriesInTerm_iff]
    intro u v i j termVal hu hv hij
    have hu_old := inLog_of_prefix (hpre u) hu
    have hv_old := inLog_of_prefix (hpre v) hv
    have hin_v :=
      uniformLogEntriesInTerm_iff.mp hInd.uniform_log_entries_in_term u v i j termVal hu_old hv_old
        hij
    exact inLog_of_prefix_le (hpre v) hin_v (le_trans hij (inLog_le_length hv))
  · rw [leaderCompleteness_iff]
    intro p c hc hp hlt
    rw [hst'] at hc hp hlt
    have hps : p ≠ s := by
      intro heq; rw [heq, hs_sec] at hp; cases hp
    exact (inLog_congr_log (hlog_ne p hps).symm).mp
      (leaderCompleteness_iff.mp hInd.leader_completeness p c hc hp hlt)
  · rw [logsLaterThanCommittedMustHaveCommitted_iff]
    intro u c hc hex
    rw [hst'] at hc
    obtain ⟨termVal, hmem, hlt⟩ := hex
    have hin_old : InLog st c.index c.entryTerm u :=
      logsLaterThanCommittedMustHaveCommitted_iff.mp
        hInd.logs_later_than_committed_must_have_committed u c hc
        ⟨termVal, (hpre u).subset hmem, hlt⟩
    by_cases hus : u = s
    · subst hus
      exact hInd.rollback_preserves_committed hact hc hin_old
    · exact (inLog_congr_log (hlog_ne u hus).symm).mp hin_old
  · exact activeConfigsOverlapWithCommittedEntry_of_preserve
      hInd.active_configs_overlap_with_committed_entry
      (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
      (fun c hc n hin ↦ by
        by_cases hns : n = s
        · subst hns
          exact hInd.rollback_preserves_committed hact hc hin
        · exact (inLog_congr_log (hlog_ne n hns).symm).mp hin)

end LogActionConsecution

section CommitActionConsecution

variable {Server : Type*}

/-! ### `CommitEntry(s, Q, ind)` -/

/-- `MRRInd` is preserved by `CommitEntry(s, Q, ind)`. -/
theorem mrrInd_commitEntry {st st' : State Server} {s : Server} {Q : Finset Server} {ind : ℕ}
    (hInd : MRRInd st) (hact : CommitEntry s Q ind st st') : MRRInd st' := by
  obtain ⟨hprim, hQ, hin_s, hQall, hst'⟩ := commitEntry_iff.mp hact
  have hQterm : ∀ t ∈ Q, st.currentTerm t = st.currentTerm s := fun t ht ↦ (hQall t ht).2
  have hs_act : s ∈ ActiveConfigSet st := hInd.commitEntry_primary_active hprim hQ hQterm
  have hct_le : ∀ u : Server, st.configTerm u ≤ st.currentTerm s :=
    hInd.commitEntry_configTerm_le hprim hQ hQterm
  have hE1' : IndE1 st' := indE1_of_nonlog_eq hInd.toIndE1
    (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
  refine MRRInd.ofIndE1 hE1'
    (hInd.log_entry_in_term_implies_config_in_term.of_log_eq_configTerm_mono
      (by rw [hst']) (fun _ ↦ by rw [hst']))
    (hInd.primary_has_entries_it_created.congr (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.log_matching.congr (by rw [hst']))
    (hInd.primary_term_at_least_as_large_as_log_terms.congr
      (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.terms_of_entries_grow_monotonically.congr (by rw [hst']))
    (hInd.uniform_log_entries_in_term.congr (by rw [hst']))
    ?_ ?_ ?_ ?_ ?_
    (newerConfigsDisable_of_nonlog_eq hInd.newer_configs_disable_commits_in_older_term
      (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.configs_non_empty.congr (by rw [hst']))
  · rw [committedEntryIndexesAreNonZero_iff]
    intro c hc
    rw [hst'] at hc
    rcases Set.mem_insert_iff.mp hc with rfl | hold
    · exact inLog_pos hin_s
    · exact committedEntryIndexesAreNonZero_iff.mp hInd.committed_entry_indexes_are_non_zero c hold
  · rw [committedTermMatchesEntry_iff]
    intro c hc
    rw [hst'] at hc
    rcases Set.mem_insert_iff.mp hc with rfl | hold
    · rfl
    · exact committedTermMatchesEntry_iff.mp hInd.committed_term_matches_entry c hold
  · rw [leaderCompleteness_iff]
    intro p c hc hp hlt
    rw [hst'] at hc hp hlt
    rcases Set.mem_insert_iff.mp hc with rfl | hold
    · dsimp only at hlt
      have hct_p :=
        primaryConfigTermEqualToCurrentTerm_iff.mp hInd.primary_config_term_eq_current_term p hp
      have hle := hct_le p
      omega
    · exact (inLog_congr_log (by rw [hst'])).mpr
        (leaderCompleteness_iff.mp hInd.leader_completeness p c hold hp hlt)
  · rw [logsLaterThanCommittedMustHaveCommitted_iff]
    intro u c hc hex
    rw [hst'] at hc hex
    rcases Set.mem_insert_iff.mp hc with rfl | hold
    · obtain ⟨termVal, hmem, hlt⟩ := hex
      dsimp only at hlt
      obtain ⟨w, hw⟩ :=
        logEntryInTermImpliesConfigInTerm_iff.mp
          hInd.log_entry_in_term_implies_config_in_term u termVal hmem
      have hle := hct_le w
      omega
    · exact (inLog_congr_log (by rw [hst'])).mpr
        (logsLaterThanCommittedMustHaveCommitted_iff.mp
          hInd.logs_later_than_committed_must_have_committed u c hold hex)
  · rw [activeConfigsOverlapWithCommittedEntry_iff]
    intro c hc u hu Qu hQu
    rw [hst'] at hc
    have hact_eq : ActiveConfigSet st' = ActiveConfigSet st :=
      activeConfigSet_congr (by rw [hst']) (by rw [hst']) (by rw [hst'])
    rw [hact_eq] at hu
    have hQu' : Qu ∈ Quorums (st.config u) := by rw [hst'] at hQu; exact hQu
    rcases Set.mem_insert_iff.mp hc with rfl | hold
    · obtain ⟨n, hnQ, hnQu⟩ :=
        (activeConfigsOverlap_iff.mp hInd.active_configs_overlap s u hs_act hu).exists_mem hQ hQu'
      exact ⟨n, hnQu, (inLog_congr_log (by rw [hst'])).mpr (hQall n hnQ).1⟩
    · obtain ⟨n, hnQu, hin⟩ :=
        activeConfigsOverlapWithCommittedEntry_iff.mp
          hInd.active_configs_overlap_with_committed_entry c hold u hu Qu hQu'
      exact ⟨n, hnQu, (inLog_congr_log (by rw [hst'])).mpr hin⟩

end CommitActionConsecution

end Papers.arxiv_2109_11987
