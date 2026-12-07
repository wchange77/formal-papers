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
# Consecution Proofs for Configuration, Election, and Term Actions

Preservation of the election/configuration sub-invariant `IndE1` (Section 4.3) and the full
inductive invariant `MRRInd` (Lemma 1b, `eq:ind:consecution`, Section 5.1) across the four
configuration and term actions: `SendConfig`, `Reconfig`, `BecomeLeader`, and `UpdateTerms`.

## Main results

* `Papers.arxiv_2109_11987.indE1_sendConfig`, `indE1_reconfig`, `indE1_becomeLeader`,
  `indE1_updateTerms`: Self-inductiveness of the `E₁` block on configuration/term actions.
* `Papers.arxiv_2109_11987.mrrInd_sendConfig`, `mrrInd_reconfig`, `mrrInd_becomeLeader`,
  `mrrInd_updateTerms`: Full `MRRInd` consecution for the four configuration/term actions.
-/

public section

namespace Papers.arxiv_2109_11987

variable {Server : Type*} [DecidableEq Server]

/-! ### `SendConfig(s, t)` -/

/-- Under `SendConfig s t`, every server active in `st'` inherits its configuration from an active
server in `st` (either itself if distinct from `t`, or `s` if equal to `t`). -/
private lemma sendConfig_active_witness {st st' : State Server} {s t u : Server}
    (hact : SendConfig s t st st') (hu : u ∈ ActiveConfigSet st') :
    ∃ w : Server, w ∈ ActiveConfigSet st ∧ st'.config u = st.config w := by
  obtain ⟨_, hnewer, hst'⟩ := sendConfig_iff.mp hact
  have hmono : ∀ n : Server,
      st.configTerm n < st'.configTerm n ∨
        (st'.configTerm n = st.configTerm n ∧ st.configVersion n ≤ st'.configVersion n) := by
    intro n
    rw [hst']
    by_cases hnt : n = t
    · subst hnt
      simp only [Function.update_self]
      rcases newerConfig_iff.mp hnewer with hlt | ⟨heq, hv⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, le_of_lt hv⟩
    · simp only [Function.update_of_ne hnt]
      exact Or.inr ⟨trivial, le_rfl⟩
  by_cases hut : u = t
  · subst hut
    refine ⟨s, ?_, by rw [hst']; simp only [Function.update_self]⟩
    rw [mem_activeConfigSet_iff] at hu ⊢
    obtain ⟨Q, hQ, hall⟩ := hu
    have hQ' : Q ∈ Quorums (st.config s) := by
      rw [hst'] at hQ
      simpa only [Function.update_self] using hQ
    refine ⟨Q, hQ', fun n hn ↦ ?_⟩
    have h1 := hall n hn
    rw [newerOrEqualConfig_iff] at h1 ⊢
    have hct_u : st'.configTerm u = st.configTerm s := by
      rw [hst']; simp only [Function.update_self]
    have hcv_u : st'.configVersion u = st.configVersion s := by
      rw [hst']; simp only [Function.update_self]
    rw [hct_u, hcv_u] at h1
    rcases h1 with hlt | ⟨heq, hle⟩ <;> rcases hmono n with hmt | ⟨hmt, hmv⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨heq.trans hmt, by omega⟩
  · refine ⟨u, ?_, by rw [hst']; simp only [Function.update_of_ne hut]⟩
    exact mem_activeConfigSet_of_monotone
      (by rw [hst']; simp only [Function.update_of_ne hut])
      (by rw [hst']; simp only [Function.update_of_ne hut])
      (by rw [hst']; simp only [Function.update_of_ne hut])
      hmono hu

/-- `IndE1` is preserved by `SendConfig(s, t)`. -/
theorem indE1_sendConfig {st st' : State Server} {s t : Server}
    (hE1 : IndE1 st) (hact : SendConfig s t st st') : IndE1 st' := by
  obtain ⟨ht_sec, _, hst'⟩ := sendConfig_iff.mp hact
  refine IndE1.mk (hE1.election_safety.congr (by rw [hst']) (by rw [hst'])) ?_ ?_ ?_ ?_ ?_
  · rw [primaryConfigTermEqualToCurrentTerm_iff]
    intro u hu
    rw [hst'] at hu ⊢
    have hut : u ≠ t := by
      intro heq
      rw [heq, ht_sec] at hu
      cases hu
    simp only [Function.update_of_ne hut]
    exact primaryConfigTermEqualToCurrentTerm_iff.mp hE1.primary_config_term_eq_current_term u hu
  · rw [configVersionAndTermUnique_iff]
    intro u v hveq hteq
    have huniq := configVersionAndTermUnique_iff.mp hE1.config_version_and_term_unique
    rw [hst'] at hveq hteq ⊢
    by_cases hut : u = t <;> by_cases hvt : v = t
    · subst hut hvt; rfl
    · subst hut
      simp only [Function.update_self, Function.update_of_ne hvt] at hveq hteq ⊢
      exact huniq s v hveq hteq
    · subst hvt
      simp only [Function.update_self, Function.update_of_ne hut] at hveq hteq ⊢
      exact huniq u s hveq hteq
    · simp only [Function.update_of_ne hut, Function.update_of_ne hvt] at hveq hteq ⊢
      exact huniq u v hveq hteq
  · rw [primaryInTermContainsNewestConfigOfTerm_iff]
    intro p u hp hct
    have hnew :=
      primaryInTermContainsNewestConfigOfTerm_iff.mp
        hE1.primary_in_term_contains_newest_config_of_term
    rw [hst'] at hp hct ⊢
    have hpt : p ≠ t := by
      intro heq
      rw [heq, ht_sec] at hp
      cases hp
    simp only [Function.update_of_ne hpt]
    by_cases hut : u = t
    · subst hut
      simp only [Function.update_self] at hct ⊢
      exact hnew p s hp hct
    · simp only [Function.update_of_ne hut] at hct ⊢
      exact hnew p u hp hct
  · rw [activeConfigsOverlap_iff]
    intro u v hu hv
    obtain ⟨wu, hwu, hequ⟩ := sendConfig_active_witness hact hu
    obtain ⟨wv, hwv, heqv⟩ := sendConfig_active_witness hact hv
    rw [hequ, heqv]
    exact activeConfigsOverlap_iff.mp hE1.active_configs_overlap wu wv hwu hwv
  · rw [activeConfigsSafeAtTerms_iff]
    intro u v hv Q hQ
    obtain ⟨wv, hwv, heqv⟩ := sendConfig_active_witness hact hv
    have hQ' : Q ∈ Quorums (st.config wv) := heqv ▸ hQ
    have hsafe := activeConfigsSafeAtTerms_iff.mp hE1.active_configs_safe_at_terms
    rw [hst']
    by_cases hut : u = t
    · subst hut
      simp only [Function.update_self]
      exact hsafe s wv hwv Q hQ'
    · simp only [Function.update_of_ne hut]
      exact hsafe u wv hwv Q hQ'

/-- `MRRInd` is preserved by `SendConfig(s, t)`. -/
theorem mrrInd_sendConfig {st st' : State Server} {s t : Server}
    (hInd : MRRInd st) (hact : SendConfig s t st st') : MRRInd st' := by
  have hE1' := indE1_sendConfig hInd.toIndE1 hact
  obtain ⟨ht_sec, hnewer, hst'⟩ := sendConfig_iff.mp hact
  have hct_mono : ∀ w : Server, st.configTerm w ≤ st'.configTerm w := by
    intro w
    rw [hst']
    by_cases hwt : w = t
    · subst hwt
      simp only [Function.update_self]
      exact newerConfig_configTerm_le hnewer
    · simp only [Function.update_of_ne hwt]
      exact le_rfl
  refine MRRInd.ofIndE1 hE1'
    (hInd.log_entry_in_term_implies_config_in_term.of_log_eq_configTerm_mono
      (by rw [hst']) hct_mono)
    (hInd.primary_has_entries_it_created.congr (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.log_matching.congr (by rw [hst']))
    (hInd.primary_term_at_least_as_large_as_log_terms.congr
      (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.terms_of_entries_grow_monotonically.congr (by rw [hst']))
    (hInd.uniform_log_entries_in_term.congr (by rw [hst']))
    (hInd.committed_entry_indexes_are_non_zero.congr (by rw [hst']))
    (hInd.committed_term_matches_entry.congr (by rw [hst']))
    (hInd.leader_completeness.congr (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.logs_later_than_committed_must_have_committed.congr (by rw [hst']) (by rw [hst']))
    ?_ ?_ ?_
  · rw [activeConfigsOverlapWithCommittedEntry_iff]
    intro c hc u hu Q hQ
    rw [hst'] at hc
    obtain ⟨w, hw, heqw⟩ := sendConfig_active_witness hact hu
    obtain ⟨n, hnQ, hin⟩ :=
      activeConfigsOverlapWithCommittedEntry_iff.mp
        hInd.active_configs_overlap_with_committed_entry c hc w hw Q (heqw ▸ hQ)
    exact ⟨n, hnQ, (inLog_congr_log (by rw [hst'])).mpr hin⟩
  · rw [newerConfigsDisableCommitsInOlderTerm_iff]
    intro u v Q hQ hv hlt
    have hdis :=
      newerConfigsDisableCommitsInOlderTerm_iff.mp hInd.newer_configs_disable_commits_in_older_term
    rw [hst'] at hv
    have hvt : v ≠ t := by
      intro heq
      rw [heq, ht_sec] at hv
      cases hv
    have hQ' : Q ∈ Quorums (st.config v) := by
      rw [hst'] at hQ
      simpa only [Function.update_of_ne hvt] using hQ
    rw [hst'] at hlt ⊢
    by_cases hut : u = t
    · subst hut
      simp only [Function.update_self] at hlt
      exact hdis s v Q hQ' hv hlt
    · simp only [Function.update_of_ne hut] at hlt
      exact hdis u v Q hQ' hv hlt
  · rw [configsNonEmpty_iff]
    intro u
    have hne := configsNonEmpty_iff.mp hInd.configs_non_empty
    rw [hst']
    by_cases hut : u = t
    · subst hut
      simp only [Function.update_self]
      exact hne s
    · simp only [Function.update_of_ne hut]
      exact hne u

/-! ### `Reconfig(p, newConfig)` -/

/-- Under `IndE1` and `Reconfig p newConfig`, `configTerm` is unchanged everywhere and any server
`u ≠ p` active in `st'` was active in `st` with `st.config u = st.config p`. -/
private lemma reconfig_active_of_ne {st st' : State Server} {p u : Server}
    {newConfig : Finset Server} (hE1 : IndE1 st) (hact : Reconfig p newConfig st st')
    (hup : u ≠ p) (hu : u ∈ ActiveConfigSet st') :
    u ∈ ActiveConfigSet st ∧ st.config u = st.config p := by
  obtain ⟨hprim, _, _, hcqc, htqc, _, hst'⟩ := reconfig_iff.mp hact
  have hct_p : st.configTerm p = st.currentTerm p :=
    primaryConfigTermEqualToCurrentTerm_iff.mp hE1.primary_config_term_eq_current_term p hprim
  have hct_eq : ∀ n : Server, st'.configTerm n = st.configTerm n := by
    intro n
    rw [hst']
    by_cases hnp : n = p
    · subst hnp; simp only [Function.update_self, hct_p]
    · simp only [Function.update_of_ne hnp]
  have hmono : ∀ n : Server,
      st.configTerm n < st'.configTerm n ∨
        (st'.configTerm n = st.configTerm n ∧ st.configVersion n ≤ st'.configVersion n) := by
    intro n
    refine Or.inr ⟨hct_eq n, ?_⟩
    rw [hst']
    by_cases hnp : n = p
    · subst hnp; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hnp]; exact le_rfl
  have hu_old : u ∈ ActiveConfigSet st :=
    mem_activeConfigSet_of_monotone
      (by rw [hst']; simp only [Function.update_of_ne hup])
      (by rw [hst']; simp only [Function.update_of_ne hup])
      (hct_eq u) hmono hu
  exact ⟨hu_old, (hE1.reconfig_active_eq hprim hcqc htqc hu_old).2.2⟩

/-- `IndE1` is preserved by `Reconfig(p, newConfig)`. -/
theorem indE1_reconfig {st st' : State Server} {p : Server} {newConfig : Finset Server}
    (hE1 : IndE1 st) (hact : Reconfig p newConfig st st') : IndE1 st' := by
  obtain ⟨hprim, _, hoverlap, hcqc, htqc, _, hst'⟩ := reconfig_iff.mp hact
  have hp_act : p ∈ ActiveConfigSet st := active_of_configQuorumCheck hcqc
  have hct_p : st.configTerm p = st.currentTerm p :=
    primaryConfigTermEqualToCurrentTerm_iff.mp hE1.primary_config_term_eq_current_term p hprim
  have hct_eq : ∀ n : Server, st'.configTerm n = st.configTerm n := by
    intro n
    rw [hst']
    by_cases hnp : n = p
    · subst hnp; simp only [Function.update_self, hct_p]
    · simp only [Function.update_of_ne hnp]
  refine IndE1.mk (hE1.election_safety.congr (by rw [hst']) (by rw [hst'])) ?_ ?_ ?_ ?_ ?_
  · rw [primaryConfigTermEqualToCurrentTerm_iff]
    intro u hu
    rw [hct_eq u]
    rw [hst'] at hu ⊢
    exact primaryConfigTermEqualToCurrentTerm_iff.mp hE1.primary_config_term_eq_current_term u hu
  · rw [configVersionAndTermUnique_iff]
    intro u v hveq hteq
    have huniq := configVersionAndTermUnique_iff.mp hE1.config_version_and_term_unique
    have hnew :=
      primaryInTermContainsNewestConfigOfTerm_iff.mp
        hE1.primary_in_term_contains_newest_config_of_term
    rw [hct_eq u, hct_eq v] at hteq
    rw [hst'] at hveq ⊢
    by_cases hup : u = p <;> by_cases hvp : v = p
    · subst hup hvp; rfl
    · subst hup
      simp only [Function.update_self, Function.update_of_ne hvp] at hveq
      have hle := hnew u v hprim (hteq.symm.trans hct_p)
      omega
    · subst hvp
      simp only [Function.update_self, Function.update_of_ne hup] at hveq
      have hle := hnew v u hprim (hteq.trans hct_p)
      omega
    · simp only [Function.update_of_ne hup, Function.update_of_ne hvp] at hveq ⊢
      exact huniq u v hveq hteq
  · rw [primaryInTermContainsNewestConfigOfTerm_iff]
    intro q u hq hct
    have hnew :=
      primaryInTermContainsNewestConfigOfTerm_iff.mp
        hE1.primary_in_term_contains_newest_config_of_term
    have hes := electionSafety_iff.mp hE1.election_safety
    rw [hct_eq u] at hct
    rw [hst'] at hq hct ⊢
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self]
      by_cases hup : u = q
      · subst hup; simp only [Function.update_self]; exact le_rfl
      · simp only [Function.update_of_ne hup]
        have hle := hnew q u hq hct
        omega
    · simp only [Function.update_of_ne hqp]
      by_cases hup : u = p
      · subst hup
        have hterm_eq : st.currentTerm u = st.currentTerm q := hct_p.symm.trans hct
        have heq := hes u q hprim hq hterm_eq
        exact False.elim (hqp heq.symm)
      · simp only [Function.update_of_ne hup]
        exact hnew q u hq hct
  · rw [activeConfigsOverlap_iff]
    intro u v hu hv
    by_cases hup : u = p <;> by_cases hvp : v = p
    · subst hup hvp
      exact quorumsOverlap_self _
    · subst hup
      obtain ⟨_, hcfgv⟩ := reconfig_active_of_ne hE1 hact hvp hv
      rw [hst']
      simp only [Function.update_self, Function.update_of_ne hvp, hcfgv]
      exact quorumsOverlap_symm hoverlap
    · subst hvp
      obtain ⟨_, hcfgu⟩ := reconfig_active_of_ne hE1 hact hup hu
      rw [hst']
      simp only [Function.update_self, Function.update_of_ne hup, hcfgu]
      exact hoverlap
    · obtain ⟨hu_old, _⟩ := reconfig_active_of_ne hE1 hact hup hu
      obtain ⟨hv_old, _⟩ := reconfig_active_of_ne hE1 hact hvp hv
      rw [hst']
      simp only [Function.update_of_ne hup, Function.update_of_ne hvp]
      exact activeConfigsOverlap_iff.mp hE1.active_configs_overlap u v hu_old hv_old
  · rw [activeConfigsSafeAtTerms_iff]
    intro u v hv Q hQ
    rw [hct_eq u]
    by_cases hvp : v = p
    · subst hvp
      have hQ_new : Q ∈ Quorums newConfig := by
        rw [hst'] at hQ
        simpa only [Function.update_self] using hQ
      obtain ⟨Qp, hQp, hallp⟩ := termQuorumCheck_iff.mp htqc
      obtain ⟨n, hnQp, hnQ⟩ := hoverlap.exists_mem hQp hQ_new
      have hterm_le : st.configTerm u ≤ st.currentTerm v :=
        configTerm_le_of_termQuorumCheck hE1.active_configs_safe_at_terms hp_act htqc u
      refine ⟨n, hnQ, ?_⟩
      rw [hst', hallp n hnQp]
      exact hterm_le
    · obtain ⟨hv_old, _⟩ := reconfig_active_of_ne hE1 hact hvp hv
      have hQ_old : Q ∈ Quorums (st.config v) := by
        rw [hst'] at hQ
        simpa only [Function.update_of_ne hvp] using hQ
      rw [hst']
      exact activeConfigsSafeAtTerms_iff.mp hE1.active_configs_safe_at_terms u v hv_old Q hQ_old

/-- `MRRInd` is preserved by `Reconfig(p, newConfig)`. -/
theorem mrrInd_reconfig {st st' : State Server} {p : Server} {newConfig : Finset Server}
    (hInd : MRRInd st) (hact : Reconfig p newConfig st st') : MRRInd st' := by
  have hE1' := indE1_reconfig hInd.toIndE1 hact
  obtain ⟨hprim, hne_new, hoverlap, hcqc, htqc, hoplog, hst'⟩ := reconfig_iff.mp hact
  have hp_act : p ∈ ActiveConfigSet st := active_of_configQuorumCheck hcqc
  have hct_p : st.configTerm p = st.currentTerm p :=
    primaryConfigTermEqualToCurrentTerm_iff.mp hInd.primary_config_term_eq_current_term p hprim
  have hct_eq : ∀ n : Server, st'.configTerm n = st.configTerm n := by
    intro n
    rw [hst']
    by_cases hnp : n = p
    · subst hnp; simp only [Function.update_self, hct_p]
    · simp only [Function.update_of_ne hnp]
  refine MRRInd.ofIndE1 hE1'
    (hInd.log_entry_in_term_implies_config_in_term.of_log_eq_configTerm_mono
      (by rw [hst']) (fun w ↦ le_of_eq (hct_eq w).symm))
    (hInd.primary_has_entries_it_created.congr (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.log_matching.congr (by rw [hst']))
    (hInd.primary_term_at_least_as_large_as_log_terms.congr
      (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.terms_of_entries_grow_monotonically.congr (by rw [hst']))
    (hInd.uniform_log_entries_in_term.congr (by rw [hst']))
    (hInd.committed_entry_indexes_are_non_zero.congr (by rw [hst']))
    (hInd.committed_term_matches_entry.congr (by rw [hst']))
    (hInd.leader_completeness.congr (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']))
    (hInd.logs_later_than_committed_must_have_committed.congr (by rw [hst']) (by rw [hst']))
    ?_ ?_ ?_
  · rw [activeConfigsOverlapWithCommittedEntry_iff]
    intro c hc u hu Q hQ
    rw [hst'] at hc
    by_cases hup : u = p
    · subst hup
      have hQ_new : Q ∈ Quorums newConfig := by
        rw [hst'] at hQ
        simpa only [Function.update_self] using hQ
      obtain ⟨Qc, hQc, hallc⟩ := oplogCommitment_iff.mp hoplog c hc
      obtain ⟨n, hnQc, hnQ⟩ := hoverlap.exists_mem hQc hQ_new
      exact ⟨n, hnQ, (inLog_congr_log (by rw [hst'])).mpr (hallc n hnQc)⟩
    · obtain ⟨hu_old, _⟩ := reconfig_active_of_ne hInd.toIndE1 hact hup hu
      have hQ_old : Q ∈ Quorums (st.config u) := by
        rw [hst'] at hQ
        simpa only [Function.update_of_ne hup] using hQ
      obtain ⟨n, hnQ, hin⟩ :=
        activeConfigsOverlapWithCommittedEntry_iff.mp
          hInd.active_configs_overlap_with_committed_entry c hc u hu_old Q hQ_old
      exact ⟨n, hnQ, (inLog_congr_log (by rw [hst'])).mpr hin⟩
  · rw [newerConfigsDisableCommitsInOlderTerm_iff]
    intro u v Q hQ hv hlt
    rw [hct_eq u] at hlt
    rw [hst'] at hv hlt
    by_cases hvp : v = p
    · subst hvp
      dsimp only at hlt
      have hle := configTerm_le_of_termQuorumCheck hInd.active_configs_safe_at_terms hp_act htqc u
      omega
    · have hQ_old : Q ∈ Quorums (st.config v) := by
        rw [hst'] at hQ
        simpa only [Function.update_of_ne hvp] using hQ
      rw [hst']
      exact newerConfigsDisableCommitsInOlderTerm_iff.mp
        hInd.newer_configs_disable_commits_in_older_term u v Q hQ_old hv hlt
  · rw [configsNonEmpty_iff]
    intro u
    rw [hst']
    by_cases hup : u = p
    · subst hup; simp only [Function.update_self]; exact hne_new
    · simp only [Function.update_of_ne hup]
      exact configsNonEmpty_iff.mp hInd.configs_non_empty u

/-! ### `BecomeLeader(s, Q)` -/

/-- Under `IndE1` and `BecomeLeader s Q`, `ActiveConfigSet st' ⊆ ActiveConfigSet st`. -/
private lemma becomeLeader_active_subset {st st' : State Server} {s u : Server}
    {Q : Finset Server} (hE1 : IndE1 st) (hact : BecomeLeader s Q st st')
    (hu : u ∈ ActiveConfigSet st') : u ∈ ActiveConfigSet st := by
  obtain ⟨_, hQ, hterm, hvote, _, hst'⟩ := becomeLeader_iff.mp hact
  by_cases hus : u = s
  · subst hus
    exact active_of_voting_quorum hQ hvote
  · have hlt_all : ∀ n : Server, st.configTerm n < st.currentTerm s + 1 :=
      configTerm_lt_of_voting_quorum hE1.active_configs_safe_at_terms hQ hterm hvote
    have hmono : ∀ n : Server,
        st.configTerm n < st'.configTerm n ∨
          (st'.configTerm n = st.configTerm n ∧ st.configVersion n ≤ st'.configVersion n) := by
      intro n
      rw [hst']
      by_cases hns : n = s
      · subst hns
        simp only [Function.update_self]
        exact Or.inl (hlt_all n)
      · simp only [Function.update_of_ne hns]
        exact Or.inr ⟨trivial, le_rfl⟩
    exact mem_activeConfigSet_of_monotone
      (by rw [hst']) (by rw [hst'])
      (by rw [hst']; simp only [Function.update_of_ne hus])
      hmono hu

/-- `IndE1` is preserved by `BecomeLeader(s, Q)`. -/
theorem indE1_becomeLeader {st st' : State Server} {s : Server} {Q : Finset Server}
    (hE1 : IndE1 st) (hact : BecomeLeader s Q st st') : IndE1 st' := by
  obtain ⟨hsQ, hQ, hterm, hvote, _, hst'⟩ := becomeLeader_iff.mp hact
  have hs_act : s ∈ ActiveConfigSet st := active_of_voting_quorum hQ hvote
  have hlt_all : ∀ u : Server, st.configTerm u < st.currentTerm s + 1 :=
    configTerm_lt_of_voting_quorum hE1.active_configs_safe_at_terms hQ hterm hvote
  have hterm_mono : ∀ u : Server, st.currentTerm u ≤ st'.currentTerm u := by
    intro u
    rw [hst']
    by_cases huQ : u ∈ Q
    · simp only [ite_eq_left huQ]
      exact le_of_lt (hterm u huQ)
    · simp only [ite_eq_right huQ]
      exact le_rfl
  refine IndE1.mk ?_ ?_ ?_ ?_ ?_ ?_
  · rw [electionSafety_iff]
    intro u v hu hv hteq
    have hpct := primaryConfigTermEqualToCurrentTerm_iff.mp hE1.primary_config_term_eq_current_term
    rw [hst'] at hu hv hteq
    by_cases hus : u = s <;> by_cases hvs : v = s
    · exact hus.trans hvs.symm
    · subst hus
      by_cases hvQ : v ∈ Q
      · simp only [ite_eq_right hvs, ite_eq_left hvQ] at hv; cases hv
      · simp only [ite_eq_right hvs, ite_eq_right hvQ] at hv
        simp only [ite_eq_left hsQ, ite_eq_right hvQ] at hteq
        have hct_v := hpct v hv
        have hlt := hlt_all v
        omega
    · subst hvs
      by_cases huQ : u ∈ Q
      · simp only [ite_eq_right hus, ite_eq_left huQ] at hu; cases hu
      · simp only [ite_eq_right hus, ite_eq_right huQ] at hu
        simp only [ite_eq_left hsQ, ite_eq_right huQ] at hteq
        have hct_u := hpct u hu
        have hlt := hlt_all u
        omega
    · by_cases huQ : u ∈ Q
      · simp only [ite_eq_right hus, ite_eq_left huQ] at hu; cases hu
      · by_cases hvQ : v ∈ Q
        · simp only [ite_eq_right hvs, ite_eq_left hvQ] at hv; cases hv
        · simp only [ite_eq_right hus, ite_eq_right huQ] at hu
          simp only [ite_eq_right hvs, ite_eq_right hvQ] at hv
          simp only [ite_eq_right huQ, ite_eq_right hvQ] at hteq
          exact electionSafety_iff.mp hE1.election_safety u v hu hv hteq
  · rw [primaryConfigTermEqualToCurrentTerm_iff]
    intro u hu
    rw [hst'] at hu ⊢
    by_cases hus : u = s
    · subst hus
      simp only [Function.update_self, ite_eq_left hsQ]
    · by_cases huQ : u ∈ Q
      · simp only [ite_eq_right hus, ite_eq_left huQ] at hu; cases hu
      · simp only [ite_eq_right hus, ite_eq_right huQ] at hu
        simp only [Function.update_of_ne hus, ite_eq_right huQ]
        exact primaryConfigTermEqualToCurrentTerm_iff.mp
          hE1.primary_config_term_eq_current_term u hu
  · rw [configVersionAndTermUnique_iff]
    intro u v hveq hteq
    rw [hst'] at hveq hteq ⊢
    by_cases hus : u = s <;> by_cases hvs : v = s
    · subst hus hvs; rfl
    · subst hus
      simp only [Function.update_self, Function.update_of_ne hvs] at hteq
      have hlt := hlt_all v
      omega
    · subst hvs
      simp only [Function.update_self, Function.update_of_ne hus] at hteq
      have hlt := hlt_all u
      omega
    · simp only [Function.update_of_ne hus, Function.update_of_ne hvs] at hteq
      exact configVersionAndTermUnique_iff.mp hE1.config_version_and_term_unique u v hveq hteq
  · rw [primaryInTermContainsNewestConfigOfTerm_iff]
    intro p u hp hct
    rw [hst'] at hp hct ⊢
    by_cases hps : p = s
    · subst hps
      by_cases hup : u = p
      · subst hup; exact le_rfl
      · simp only [Function.update_of_ne hup, ite_eq_left hsQ] at hct
        have hlt := hlt_all u
        omega
    · by_cases hpQ : p ∈ Q
      · simp only [ite_eq_right hps, ite_eq_left hpQ] at hp; cases hp
      · simp only [ite_eq_right hps, ite_eq_right hpQ] at hp
        by_cases hus : u = s
        · subst hus
          simp only [Function.update_self, ite_eq_right hpQ] at hct
          have hct_p :=
            primaryConfigTermEqualToCurrentTerm_iff.mp hE1.primary_config_term_eq_current_term p hp
          have hlt := hlt_all p
          omega
        · simp only [Function.update_of_ne hus, ite_eq_right hpQ] at hct
          exact primaryInTermContainsNewestConfigOfTerm_iff.mp
            hE1.primary_in_term_contains_newest_config_of_term p u hp hct
  · rw [activeConfigsOverlap_iff]
    intro u v hu hv
    have hu_old := becomeLeader_active_subset hE1 hact hu
    have hv_old := becomeLeader_active_subset hE1 hact hv
    rw [hst']
    exact activeConfigsOverlap_iff.mp hE1.active_configs_overlap u v hu_old hv_old
  · rw [activeConfigsSafeAtTerms_iff]
    intro u v hv Qv hQv
    have hv_old := becomeLeader_active_subset hE1 hact hv
    have hQv_old : Qv ∈ Quorums (st.config v) := by rw [hst'] at hQv; exact hQv
    by_cases hus : u = s
    · subst hus
      obtain ⟨n, hnQv, hnQ⟩ :=
        (activeConfigsOverlap_iff.mp hE1.active_configs_overlap v u hv_old hs_act).exists_mem
          hQv_old hQ
      refine ⟨n, hnQv, ?_⟩
      rw [hst']
      simp only [Function.update_self, ite_eq_left hnQ]
      exact le_rfl
    · obtain ⟨n, hnQv, hle⟩ :=
        activeConfigsSafeAtTerms_iff.mp hE1.active_configs_safe_at_terms u v hv_old Qv hQv_old
      refine ⟨n, hnQv, ?_⟩
      have hct_u : st'.configTerm u = st.configTerm u := by
        rw [hst']; simp only [Function.update_of_ne hus]
      rw [hct_u]
      exact le_trans hle (hterm_mono n)

/-- `MRRInd` is preserved by `BecomeLeader(s, Q)`. -/
theorem mrrInd_becomeLeader {st st' : State Server} {s : Server} {Q : Finset Server}
    (hInd : MRRInd st) (hact : BecomeLeader s Q st st') : MRRInd st' := by
  have hE1' := indE1_becomeLeader hInd.toIndE1 hact
  obtain ⟨hsQ, hQ, hterm, hvote, hlogUp, hst'⟩ := becomeLeader_iff.mp hact
  have hs_act : s ∈ ActiveConfigSet st := active_of_voting_quorum hQ hvote
  have hlt_all : ∀ u : Server, st.configTerm u < st.currentTerm s + 1 :=
    configTerm_lt_of_voting_quorum hInd.active_configs_safe_at_terms hQ hterm hvote
  have hct_mono : ∀ u : Server, st.configTerm u ≤ st'.configTerm u := by
    intro u
    rw [hst']
    by_cases hus : u = s
    · subst hus; simp only [Function.update_self]; exact le_of_lt (hlt_all u)
    · simp only [Function.update_of_ne hus]; exact le_rfl
  have hterm_mono : ∀ u : Server, st.currentTerm u ≤ st'.currentTerm u := by
    intro u
    rw [hst']
    by_cases huQ : u ∈ Q
    · simp only [ite_eq_left huQ]; exact le_of_lt (hterm u huQ)
    · simp only [ite_eq_right huQ]; exact le_rfl
  refine MRRInd.ofIndE1 hE1'
    (hInd.log_entry_in_term_implies_config_in_term.of_log_eq_configTerm_mono
      (by rw [hst']) hct_mono)
    ?_
    (hInd.log_matching.congr (by rw [hst']))
    ?_
    (hInd.terms_of_entries_grow_monotonically.congr (by rw [hst']))
    (hInd.uniform_log_entries_in_term.congr (by rw [hst']))
    (hInd.committed_entry_indexes_are_non_zero.congr (by rw [hst']))
    (hInd.committed_term_matches_entry.congr (by rw [hst']))
    ?_
    (hInd.logs_later_than_committed_must_have_committed.congr (by rw [hst']) (by rw [hst']))
    ?_ ?_
    (hInd.configs_non_empty.congr (by rw [hst']))
  · rw [primaryHasEntriesItCreated_iff]
    intro p u hp i hin
    rw [hst'] at hp
    by_cases hps : p = s
    · subst hps
      have hterm_p : st'.currentTerm p = st.currentTerm p + 1 := by
        rw [hst']; simp only [ite_eq_left hsQ]
      rw [hterm_p] at hin
      have hmem : st.currentTerm p + 1 ∈ st.log u :=
        inLog_mem_log ((inLog_congr_log (by rw [hst'])).mp hin)
      have hlt := hInd.log_term_lt_of_voting_quorum hQ hterm hvote hmem
      omega
    · by_cases hpQ : p ∈ Q
      · simp only [ite_eq_right hps, ite_eq_left hpQ] at hp; cases hp
      · simp only [ite_eq_right hps, ite_eq_right hpQ] at hp
        have hterm_p : st'.currentTerm p = st.currentTerm p := by
          rw [hst']; simp only [ite_eq_right hpQ]
        rw [hterm_p] at hin ⊢
        have hlog_eq : ∀ w : Server, st'.log w = st.log w := fun _ ↦ by rw [hst']
        have hin' : InLog st i (st.currentTerm p) u := (inLog_congr_log (hlog_eq u)).mp hin
        exact (inLog_congr_log (hlog_eq p)).mpr
          (primaryHasEntriesItCreated_iff.mp hInd.primary_has_entries_it_created p u hp i hin')
  · rw [primaryTermAtLeastAsLargeAsLogTerms_iff]
    intro p hp termVal hmem
    rw [hst'] at hp hmem ⊢
    by_cases hps : p = s
    · subst hps
      simp only [ite_eq_left hsQ]
      exact le_of_lt (hInd.log_term_lt_of_voting_quorum hQ hterm hvote hmem)
    · by_cases hpQ : p ∈ Q
      · simp only [ite_eq_right hps, ite_eq_left hpQ] at hp; cases hp
      · simp only [ite_eq_right hps, ite_eq_right hpQ] at hp
        simp only [ite_eq_right hpQ]
        exact primaryTermAtLeastAsLargeAsLogTerms_iff.mp
          hInd.primary_term_at_least_as_large_as_log_terms p hp termVal hmem
  · rw [leaderCompleteness_iff]
    intro p c hc hp hlt
    rw [hst'] at hc hp
    by_cases hps : p = s
    · subst hps
      obtain ⟨n, hnQ, hin_n⟩ :=
        activeConfigsOverlapWithCommittedEntry_iff.mp
          hInd.active_configs_overlap_with_committed_entry c hc p hs_act Q hQ
      have hct_eq : c.entryTerm = c.commitTerm :=
        committedTermMatchesEntry_iff.mp hInd.committed_term_matches_entry c hc
      have hle_last : c.entryTerm ≤ lastTerm (st.log n) :=
        inLog_le_lastTerm hInd.terms_of_entries_grow_monotonically hin_n
      have hup := logUpToDate_iff.mp (hlogUp n hnQ)
      have hlat :=
        logsLaterThanCommittedMustHaveCommitted_iff.mp
          hInd.logs_later_than_committed_must_have_committed
      have hin_p : InLog st c.index c.entryTerm p := by
        rcases hup with hlt_last | ⟨heq_last, hle_len⟩
        · have hpos_p : 0 < (st.log p).length := by
            by_contra h0
            have hnil : st.log p = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hnil, lastTerm_nil] at hlt_last
            omega
          exact hlat p c hc ⟨lastTerm (st.log p), inLog_mem_log (inLog_lastTerm hpos_p), by omega⟩
        · by_cases hgt : c.commitTerm < lastTerm (st.log n)
          · have hpos_p : 0 < (st.log p).length := by
              by_contra h0
              have hnil : st.log p = [] := List.eq_nil_of_length_eq_zero (by omega)
              rw [hnil, lastTerm_nil] at heq_last
              omega
            exact hlat p c hc
              ⟨lastTerm (st.log p), inLog_mem_log (inLog_lastTerm hpos_p), by omega⟩
          · have heq_term : lastTerm (st.log p) = c.entryTerm := by omega
            have hc_le_n : c.index ≤ (st.log n).length := inLog_le_length hin_n
            have hpos_p : 0 < (st.log p).length := by
              have hpos_c := inLog_pos hin_n
              omega
            have hin_last_p : InLog st (st.log p).length c.entryTerm p := by
              rw [← heq_term]
              exact inLog_lastTerm hpos_p
            exact uniformLogEntriesInTerm_iff.mp hInd.uniform_log_entries_in_term
              n p c.index (st.log p).length c.entryTerm hin_n hin_last_p (by omega)
      exact (inLog_congr_log (by rw [hst'])).mpr hin_p
    · by_cases hpQ : p ∈ Q
      · simp only [ite_eq_right hps, ite_eq_left hpQ] at hp; cases hp
      · simp only [ite_eq_right hps, ite_eq_right hpQ] at hp
        have hterm_p : st'.currentTerm p = st.currentTerm p := by
          rw [hst']; simp only [ite_eq_right hpQ]
        rw [hterm_p] at hlt
        exact (inLog_congr_log (by rw [hst'])).mpr
          (leaderCompleteness_iff.mp hInd.leader_completeness p c hc hp hlt)
  · rw [activeConfigsOverlapWithCommittedEntry_iff]
    intro c hc u hu Qu hQu
    rw [hst'] at hc
    have hu_old := becomeLeader_active_subset hInd.toIndE1 hact hu
    have hQu_old : Qu ∈ Quorums (st.config u) := by rw [hst'] at hQu; exact hQu
    obtain ⟨n, hnQu, hin⟩ :=
      activeConfigsOverlapWithCommittedEntry_iff.mp
        hInd.active_configs_overlap_with_committed_entry c hc u hu_old Qu hQu_old
    exact ⟨n, hnQu, (inLog_congr_log (by rw [hst'])).mpr hin⟩
  · rw [newerConfigsDisableCommitsInOlderTerm_iff]
    intro u v Qv hQv hv hlt
    have hdis_inv :=
      newerConfigsDisableCommitsInOlderTerm_iff.mp hInd.newer_configs_disable_commits_in_older_term
    have hQv_old : Qv ∈ Quorums (st.config v) := by rw [hst'] at hQv; exact hQv
    rw [hst'] at hv
    by_cases hvs : v = s
    · subst hvs
      have hterm_v : st'.currentTerm v = st.currentTerm v + 1 := by
        rw [hst']; simp only [ite_eq_left hsQ]
      rw [hterm_v] at hlt
      by_cases huv : u = v
      · subst huv
        have hct_u : st'.configTerm u = st.currentTerm u + 1 := by
          rw [hst']; simp only [Function.update_self]
        omega
      · have hct_u : st'.configTerm u = st.configTerm u := by
          rw [hst']; simp only [Function.update_of_ne huv]
        have hlt_u := hlt_all u
        omega
    · by_cases hvQ : v ∈ Q
      · simp only [ite_eq_right hvs, ite_eq_left hvQ] at hv; cases hv
      · simp only [ite_eq_right hvs, ite_eq_right hvQ] at hv
        have hterm_v : st'.currentTerm v = st.currentTerm v := by
          rw [hst']; simp only [ite_eq_right hvQ]
        rw [hterm_v] at hlt ⊢
        by_cases hus : u = s
        · subst hus
          have hct_u : st'.configTerm u = st.currentTerm u + 1 := by
            rw [hst']; simp only [Function.update_self]
          rw [hct_u] at hlt
          by_cases hv_act : v ∈ ActiveConfigSet st
          · obtain ⟨n, hnQv, hnQ⟩ :=
              (activeConfigsOverlap_iff.mp hInd.active_configs_overlap v u hv_act hs_act).exists_mem
                hQv_old hQ
            refine ⟨n, hnQv, ?_⟩
            rw [hst']; simp only [ite_eq_left hnQ]; exact hlt
          · have hdis : ¬ (∃ Q' ∈ Quorums (st.config v),
                ∀ m ∈ Q', NewerOrEqualConfig st v m) := by
              rwa [← mem_activeConfigSet_iff]
            push Not at hdis
            obtain ⟨m, hmQv, hnot_ge⟩ := hdis Qv hQv_old
            have hnewer_mv : NewerConfig st m v := by
              by_contra hnot
              exact hnot_ge (newerOrEqualConfig_iff_not_newerConfig.mpr hnot)
            have hct_v : st.configTerm v = st.currentTerm v :=
              primaryConfigTermEqualToCurrentTerm_iff.mp
                hInd.primary_config_term_eq_current_term v hv
            have hlt_mv : st.currentTerm v < st.configTerm m := by
              rcases newerConfig_iff.mp hnewer_mv with hlt_m | ⟨heq_m, hlt_ver⟩
              · omega
              · have hle_ver :=
                  primaryInTermContainsNewestConfigOfTerm_iff.mp
                    hInd.primary_in_term_contains_newest_config_of_term v m hv (heq_m.trans hct_v)
                omega
            obtain ⟨n, hnQv, hn_gt⟩ := hdis_inv m v Qv hQv_old hv hlt_mv
            exact ⟨n, hnQv, lt_of_lt_of_le hn_gt (hterm_mono n)⟩
        · have hct_u : st'.configTerm u = st.configTerm u := by
            rw [hst']; simp only [Function.update_of_ne hus]
          rw [hct_u] at hlt
          obtain ⟨n, hnQv, hn_gt⟩ := hdis_inv u v Qv hQv_old hv hlt
          exact ⟨n, hnQv, lt_of_lt_of_le hn_gt (hterm_mono n)⟩

/-! ### `UpdateTerms(s, t)` -/

/-- `IndE1` is preserved by `UpdateTerms(s, t)`. -/
theorem indE1_updateTerms {st st' : State Server} {s t : Server}
    (hE1 : IndE1 st) (hact : UpdateTerms s t st st') : IndE1 st' := by
  obtain ⟨hlt_st, hst'⟩ := updateTerms_iff.mp hact
  have hterm_mono : ∀ u : Server, st.currentTerm u ≤ st'.currentTerm u := by
    intro u
    rw [hst']
    by_cases hut : u = t
    · subst hut; simp only [Function.update_self]; exact le_of_lt hlt_st
    · simp only [Function.update_of_ne hut]; exact le_rfl
  refine
    { election_safety := ?_
      primary_config_term_eq_current_term := ?_
      config_version_and_term_unique :=
        hE1.config_version_and_term_unique.congr (by rw [hst']) (by rw [hst']) (by rw [hst'])
      primary_in_term_contains_newest_config_of_term := ?_
      active_configs_overlap := ?_
      active_configs_safe_at_terms := ?_ }
  · rw [electionSafety_iff]
    intro u v hu hv hteq
    rw [hst'] at hu hv hteq
    have hut : u ≠ t := by
      intro heq; subst heq; simp only [Function.update_self] at hu; cases hu
    have hvt : v ≠ t := by
      intro heq; subst heq; simp only [Function.update_self] at hv; cases hv
    simp only [Function.update_of_ne hut] at hu hteq
    simp only [Function.update_of_ne hvt] at hv hteq
    exact electionSafety_iff.mp hE1.election_safety u v hu hv hteq
  · rw [primaryConfigTermEqualToCurrentTerm_iff]
    intro u hu
    rw [hst'] at hu ⊢
    have hut : u ≠ t := by
      intro heq; subst heq; simp only [Function.update_self] at hu; cases hu
    simp only [Function.update_of_ne hut] at hu ⊢
    exact primaryConfigTermEqualToCurrentTerm_iff.mp hE1.primary_config_term_eq_current_term u hu
  · rw [primaryInTermContainsNewestConfigOfTerm_iff]
    intro p u hp hct
    rw [hst'] at hp hct ⊢
    have hpt : p ≠ t := by
      intro heq; subst heq; simp only [Function.update_self] at hp; cases hp
    simp only [Function.update_of_ne hpt] at hp hct
    exact primaryInTermContainsNewestConfigOfTerm_iff.mp
      hE1.primary_in_term_contains_newest_config_of_term p u hp hct
  · rw [activeConfigsOverlap_iff]
    intro u v hu hv
    have hact_eq : ActiveConfigSet st' = ActiveConfigSet st :=
      activeConfigSet_congr (by rw [hst']) (by rw [hst']) (by rw [hst'])
    rw [hact_eq] at hu hv
    rw [hst']
    exact activeConfigsOverlap_iff.mp hE1.active_configs_overlap u v hu hv
  · rw [activeConfigsSafeAtTerms_iff]
    intro u v hv Q hQ
    have hact_eq : ActiveConfigSet st' = ActiveConfigSet st :=
      activeConfigSet_congr (by rw [hst']) (by rw [hst']) (by rw [hst'])
    rw [hact_eq] at hv
    have hQ' : Q ∈ Quorums (st.config v) := by rw [hst'] at hQ; exact hQ
    obtain ⟨n, hnQ, hle⟩ :=
      activeConfigsSafeAtTerms_iff.mp hE1.active_configs_safe_at_terms u v hv Q hQ'
    refine ⟨n, hnQ, ?_⟩
    have hct_u : st'.configTerm u = st.configTerm u := by rw [hst']
    rw [hct_u]
    exact le_trans hle (hterm_mono n)

/-- `MRRInd` is preserved by `UpdateTerms(s, t)`. -/
theorem mrrInd_updateTerms {st st' : State Server} {s t : Server}
    (hInd : MRRInd st) (hact : UpdateTerms s t st st') : MRRInd st' := by
  have hE1' := indE1_updateTerms hInd.toIndE1 hact
  obtain ⟨hlt_st, hst'⟩ := updateTerms_iff.mp hact
  have hterm_mono : ∀ u : Server, st.currentTerm u ≤ st'.currentTerm u := by
    intro u
    rw [hst']
    by_cases hut : u = t
    · subst hut; simp only [Function.update_self]; exact le_of_lt hlt_st
    · simp only [Function.update_of_ne hut]; exact le_rfl
  refine MRRInd.ofIndE1 hE1'
    (hInd.log_entry_in_term_implies_config_in_term.of_log_eq_configTerm_mono
      (by rw [hst']) (fun _ ↦ by rw [hst']))
    ?_
    (hInd.log_matching.congr (by rw [hst']))
    ?_
    (hInd.terms_of_entries_grow_monotonically.congr (by rw [hst']))
    (hInd.uniform_log_entries_in_term.congr (by rw [hst']))
    (hInd.committed_entry_indexes_are_non_zero.congr (by rw [hst']))
    (hInd.committed_term_matches_entry.congr (by rw [hst']))
    ?_
    (hInd.logs_later_than_committed_must_have_committed.congr (by rw [hst']) (by rw [hst']))
    ?_ ?_
    (hInd.configs_non_empty.congr (by rw [hst']))
  · rw [primaryHasEntriesItCreated_iff]
    intro p u hp i hin
    rw [hst'] at hp
    have hpt : p ≠ t := by
      intro heq; subst heq; simp only [Function.update_self] at hp; cases hp
    simp only [Function.update_of_ne hpt] at hp
    have htp : st'.currentTerm p = st.currentTerm p := by
      rw [hst']; simp only [Function.update_of_ne hpt]
    rw [htp] at hin ⊢
    have hlog_eq : ∀ w : Server, st'.log w = st.log w := fun w ↦ by rw [hst']
    have hin' : InLog st i (st.currentTerm p) u := (inLog_congr_log (hlog_eq u)).mp hin
    exact (inLog_congr_log (hlog_eq p)).mpr
      (primaryHasEntriesItCreated_iff.mp hInd.primary_has_entries_it_created p u hp i hin')
  · rw [primaryTermAtLeastAsLargeAsLogTerms_iff]
    intro p hp termVal hmem
    rw [hst'] at hp hmem ⊢
    have hpt : p ≠ t := by
      intro heq; subst heq; simp only [Function.update_self] at hp; cases hp
    simp only [Function.update_of_ne hpt] at hp ⊢
    exact primaryTermAtLeastAsLargeAsLogTerms_iff.mp
      hInd.primary_term_at_least_as_large_as_log_terms p hp termVal hmem
  · rw [leaderCompleteness_iff]
    intro p c hc hp hlt
    rw [hst'] at hc hp hlt
    have hpt : p ≠ t := by
      intro heq; subst heq; simp only [Function.update_self] at hp; cases hp
    simp only [Function.update_of_ne hpt] at hp hlt
    have hlog_p : st'.log p = st.log p := by rw [hst']
    exact (inLog_congr_log hlog_p).mpr
      (leaderCompleteness_iff.mp hInd.leader_completeness p c hc hp hlt)
  · rw [activeConfigsOverlapWithCommittedEntry_iff]
    intro c hc u hu Q hQ
    rw [hst'] at hc
    have hact_eq : ActiveConfigSet st' = ActiveConfigSet st :=
      activeConfigSet_congr (by rw [hst']) (by rw [hst']) (by rw [hst'])
    rw [hact_eq] at hu
    have hQ' : Q ∈ Quorums (st.config u) := by rw [hst'] at hQ; exact hQ
    obtain ⟨n, hnQ, hin⟩ :=
      activeConfigsOverlapWithCommittedEntry_iff.mp
        hInd.active_configs_overlap_with_committed_entry c hc u hu Q hQ'
    have hlog_n : st'.log n = st.log n := by rw [hst']
    exact ⟨n, hnQ, (inLog_congr_log hlog_n).mpr hin⟩
  · rw [newerConfigsDisableCommitsInOlderTerm_iff]
    intro u v Q hQ hv hlt
    rw [hst'] at hv hlt
    have hvt : v ≠ t := by
      intro heq; subst heq; simp only [Function.update_self] at hv; cases hv
    simp only [Function.update_of_ne hvt] at hv hlt
    have hQ' : Q ∈ Quorums (st.config v) := by rw [hst'] at hQ; exact hQ
    obtain ⟨n, hnQ, hn_gt⟩ :=
      newerConfigsDisableCommitsInOlderTerm_iff.mp
        hInd.newer_configs_disable_commits_in_older_term u v Q hQ' hv hlt
    refine ⟨n, hnQ, ?_⟩
    have htv : st'.currentTerm v = st.currentTerm v := by
      rw [hst']; simp only [Function.update_of_ne hvt]
    rw [htv]
    exact lt_of_lt_of_le hn_gt (hterm_mono n)

end Papers.arxiv_2109_11987
