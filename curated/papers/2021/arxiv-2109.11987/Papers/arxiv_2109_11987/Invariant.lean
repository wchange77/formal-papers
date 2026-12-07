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

public import Papers.arxiv_2109_11987.Spec

/-!
# Inductive Invariant `MRRInd` and Initiation Proof

Formalization of the 20-conjunct inductive invariant `MRRInd` from Section 4 (Figure 4) of
William Schultz, Ian Dardik, and Stavros Tripakis, *"Formal Verification of a Distributed Dynamic
Reconfiguration Protocol"* (`arXiv:2109.11987`), together with the initiation half of Lemma 1
(`eq:ind:initiation`) and core structural lemmas used in the consecution proof.

Figure 4's first conjunct `TypeOK` (group `T`) is statically enforced by the Lean type `State`;
the remaining 19 semantic conjuncts are grouped into `E₁` (6 election/configuration invariants),
`L₁` (3 core log invariants), `L₂` (3 auxiliary log invariants), `C₁` (2 basic commitment
invariants), `C₂` (4 leader-completeness and commitment invariants), and `N` (`ConfigsNonEmpty`).

## Main definitions

* `Papers.arxiv_2109_11987.IndE1`: Self-inductive election/configuration sub-invariant `E₁`
  (Section 4.3).
* `Papers.arxiv_2109_11987.MRRInd`: Complete inductive invariant (Figure 4).

## Main results

* `Papers.arxiv_2109_11987.indE1_init`: Initiation for the `E₁` sub-invariant.
* `Papers.arxiv_2109_11987.mrrInd_init`: Initiation for `MRRInd` (Lemma 1a, `eq:ind:initiation`).
-/

public section

namespace Papers.arxiv_2109_11987

section Conjuncts

variable {Server : Type*}

/-! ### Group `E₁`: Election and Configuration Invariants -/

/-- `ElectionSafety`: at most one primary exists in any given term (Figure 4, group `E₁`). -/
def ElectionSafety (st : State Server) : Prop :=
  ∀ s t : Server, st.state s = .primary → st.state t = .primary →
    st.currentTerm s = st.currentTerm t → s = t

/-- `PrimaryConfigTermEqualToCurrentTerm`: every primary's `configTerm` equals its `currentTerm`
(Figure 4, group `E₁`). -/
def PrimaryConfigTermEqualToCurrentTerm (st : State Server) : Prop :=
  ∀ s : Server, st.state s = .primary → st.configTerm s = st.currentTerm s

/-- `ConfigVersionAndTermUnique`: configurations with the same `(configVersion, configTerm)` have
the same member set (Figure 4, group `E₁`). -/
def ConfigVersionAndTermUnique (st : State Server) : Prop :=
  ∀ s t : Server, st.configVersion s = st.configVersion t →
    st.configTerm s = st.configTerm t → st.config s = st.config t

/-- `PrimaryInTermContainsNewestConfigOfTerm`: every primary holds a configuration version at least
as large as every configuration from its term (Figure 4, group `E₁`). -/
def PrimaryInTermContainsNewestConfigOfTerm (st : State Server) : Prop :=
  ∀ p s : Server, st.state p = .primary → st.configTerm s = st.currentTerm p →
    st.configVersion s ≤ st.configVersion p

/-- `ActiveConfigsOverlap`: any two active configurations have overlapping quorums (Figure 4,
group `E₁`). -/
def ActiveConfigsOverlap (st : State Server) : Prop :=
  ∀ s t : Server, s ∈ ActiveConfigSet st → t ∈ ActiveConfigSet st →
    QuorumsOverlap (st.config s) (st.config t)

/-- `ActiveConfigsSafeAtTerms`: for every server `s` and every active configuration `t`, every
quorum of `st.config t` contains a server whose `currentTerm` is at least `st.configTerm s`
(Figure 4, group `E₁`). -/
def ActiveConfigsSafeAtTerms (st : State Server) : Prop :=
  ∀ s t : Server, t ∈ ActiveConfigSet st →
    ∀ Q ∈ Quorums (st.config t), ∃ n ∈ Q, st.configTerm s ≤ st.currentTerm n

/-! ### Group `L₁`: Core Log Invariants -/

/-- `LogEntryInTermImpliesConfigInTerm`: every term appearing in any server's log is bounded above
by some server's `configTerm` (Figure 4, group `L₁`). -/
def LogEntryInTermImpliesConfigInTerm (st : State Server) : Prop :=
  ∀ s : Server, ∀ t ∈ st.log s, ∃ w : Server, t ≤ st.configTerm w

/-- `PrimaryHasEntriesItCreated`: if a server's log contains an entry from a primary's current
term, then the primary's log contains that entry at the same index (Figure 4, group `L₁`). -/
def PrimaryHasEntriesItCreated (st : State Server) : Prop :=
  ∀ p s : Server, st.state p = .primary →
    ∀ i : ℕ, InLog st i (st.currentTerm p) s → InLog st i (st.currentTerm p) p

/-- `LogMatching`: if two servers' logs agree on an entry `(i, t)`, then their prefixes of length
`i` are identical (Figure 4, group `L₁`). -/
def LogMatching (st : State Server) : Prop :=
  ∀ s t : Server, ∀ i termVal : ℕ,
    InLog st i termVal s → InLog st i termVal t → (st.log s).take i = (st.log t).take i

/-! ### Group `L₂`: Auxiliary Log Invariants -/

/-- `PrimaryTermAtLeastAsLargeAsLogTerms`: every entry in a primary's log has term at most the
primary's `currentTerm` (Figure 4, group `L₂`). -/
def PrimaryTermAtLeastAsLargeAsLogTerms (st : State Server) : Prop :=
  ∀ p : Server, st.state p = .primary → ∀ t ∈ st.log p, t ≤ st.currentTerm p

/-- `TermsOfEntriesGrowMonotonically`: entry terms are weakly increasing along every server's log
(Figure 4, group `L₂`). -/
def TermsOfEntriesGrowMonotonically (st : State Server) : Prop :=
  ∀ s : Server, (st.log s).Pairwise (· ≤ ·)

/-- `UniformLogEntriesInTerm`: if server `s` has term `T` at index `i` and server `t` has the same
term `T` at index `j ≥ i`, then server `t` also has term `T` at index `i` (Figure 4, group
`L₂`). -/
def UniformLogEntriesInTerm (st : State Server) : Prop :=
  ∀ s t : Server, ∀ i j termVal : ℕ,
    InLog st i termVal s → InLog st j termVal t → i ≤ j → InLog st i termVal t

/-! ### Group `C₁`: Basic Commitment Invariants -/

/-- `CommittedEntryIndexesAreNonZero`: every committed entry has positive 1-based log index
(Figure 4, group `C₁`). -/
def CommittedEntryIndexesAreNonZero (st : State Server) : Prop :=
  ∀ c ∈ st.committed, 0 < c.index

/-- `CommittedTermMatchesEntry`: every committed entry's log entry term equals its commit term
(Figure 4, group `C₁`). -/
def CommittedTermMatchesEntry (st : State Server) : Prop :=
  ∀ c ∈ st.committed, c.entryTerm = c.commitTerm

/-! ### Group `C₂`: Commitment and Reconfiguration Coupling Invariants -/

/-- `LogsLaterThanCommittedMustHaveCommitted`: any server whose log contains an entry from a term
strictly greater than a committed entry's commit term must contain that committed entry (Figure 4,
group `C₂`). -/
def LogsLaterThanCommittedMustHaveCommitted (st : State Server) : Prop :=
  ∀ s : Server, ∀ c ∈ st.committed,
    (∃ t ∈ st.log s, c.commitTerm < t) → InLog st c.index c.entryTerm s

/-- `ActiveConfigsOverlapWithCommittedEntry`: every quorum of every active configuration contains
a server holding each committed entry (Figure 4, group `C₂`). -/
def ActiveConfigsOverlapWithCommittedEntry (st : State Server) : Prop :=
  ∀ c ∈ st.committed, ∀ s : Server, s ∈ ActiveConfigSet st →
    ∀ Q ∈ Quorums (st.config s), ∃ n ∈ Q, InLog st c.index c.entryTerm n

/-- `NewerConfigsDisableCommitsInOlderTerm`: if a primary `t` has `currentTerm t < configTerm s`
for some server `s`, then every quorum of `st.config t` contains a server in a term strictly
greater than `currentTerm t` (Figure 4, group `C₂`). -/
def NewerConfigsDisableCommitsInOlderTerm (st : State Server) : Prop :=
  ∀ s t : Server, ∀ Q ∈ Quorums (st.config t),
    st.state t = .primary → st.currentTerm t < st.configTerm s →
      ∃ n ∈ Q, st.currentTerm t < st.currentTerm n

/-! ### Group `N`: Configuration Non-Emptiness -/

/-- `ConfigsNonEmpty`: every server's installed configuration is nonempty (Figure 4, group `N`). -/
def ConfigsNonEmpty (st : State Server) : Prop :=
  ∀ s : Server, (st.config s).Nonempty

/-! ### Characterization Lemmas for Conjuncts -/

/-- Characterization of `ElectionSafety`. -/
theorem electionSafety_iff {st : State Server} :
    ElectionSafety st ↔
      ∀ s t : Server, st.state s = .primary → st.state t = .primary →
        st.currentTerm s = st.currentTerm t → s = t := Iff.rfl

/-- Characterization of `PrimaryConfigTermEqualToCurrentTerm`. -/
theorem primaryConfigTermEqualToCurrentTerm_iff {st : State Server} :
    PrimaryConfigTermEqualToCurrentTerm st ↔
      ∀ s : Server, st.state s = .primary → st.configTerm s = st.currentTerm s := Iff.rfl

/-- Characterization of `ConfigVersionAndTermUnique`. -/
theorem configVersionAndTermUnique_iff {st : State Server} :
    ConfigVersionAndTermUnique st ↔
      ∀ s t : Server, st.configVersion s = st.configVersion t →
        st.configTerm s = st.configTerm t → st.config s = st.config t := Iff.rfl

/-- Characterization of `PrimaryInTermContainsNewestConfigOfTerm`. -/
theorem primaryInTermContainsNewestConfigOfTerm_iff {st : State Server} :
    PrimaryInTermContainsNewestConfigOfTerm st ↔
      ∀ p s : Server, st.state p = .primary → st.configTerm s = st.currentTerm p →
        st.configVersion s ≤ st.configVersion p := Iff.rfl

/-- Characterization of `ActiveConfigsOverlap`. -/
theorem activeConfigsOverlap_iff {st : State Server} :
    ActiveConfigsOverlap st ↔
      ∀ s t : Server, s ∈ ActiveConfigSet st → t ∈ ActiveConfigSet st →
        QuorumsOverlap (st.config s) (st.config t) := Iff.rfl

/-- Characterization of `ActiveConfigsSafeAtTerms`. -/
theorem activeConfigsSafeAtTerms_iff {st : State Server} :
    ActiveConfigsSafeAtTerms st ↔
      ∀ s t : Server, t ∈ ActiveConfigSet st →
        ∀ Q ∈ Quorums (st.config t), ∃ n ∈ Q, st.configTerm s ≤ st.currentTerm n := Iff.rfl

/-- Characterization of `LogEntryInTermImpliesConfigInTerm`. -/
theorem logEntryInTermImpliesConfigInTerm_iff {st : State Server} :
    LogEntryInTermImpliesConfigInTerm st ↔
      ∀ s : Server, ∀ t ∈ st.log s, ∃ w : Server, t ≤ st.configTerm w := Iff.rfl

/-- Characterization of `PrimaryHasEntriesItCreated`. -/
theorem primaryHasEntriesItCreated_iff {st : State Server} :
    PrimaryHasEntriesItCreated st ↔
      ∀ p s : Server, st.state p = .primary →
        ∀ i : ℕ, InLog st i (st.currentTerm p) s → InLog st i (st.currentTerm p) p := Iff.rfl

/-- Characterization of `LogMatching`. -/
theorem logMatching_iff {st : State Server} :
    LogMatching st ↔
      ∀ s t : Server, ∀ i termVal : ℕ,
        InLog st i termVal s → InLog st i termVal t →
          (st.log s).take i = (st.log t).take i := Iff.rfl

/-- Characterization of `PrimaryTermAtLeastAsLargeAsLogTerms`. -/
theorem primaryTermAtLeastAsLargeAsLogTerms_iff {st : State Server} :
    PrimaryTermAtLeastAsLargeAsLogTerms st ↔
      ∀ p : Server, st.state p = .primary → ∀ t ∈ st.log p, t ≤ st.currentTerm p := Iff.rfl

/-- Characterization of `TermsOfEntriesGrowMonotonically`. -/
theorem termsOfEntriesGrowMonotonically_iff {st : State Server} :
    TermsOfEntriesGrowMonotonically st ↔
      ∀ s : Server, (st.log s).Pairwise (· ≤ ·) := Iff.rfl

/-- Characterization of `UniformLogEntriesInTerm`. -/
theorem uniformLogEntriesInTerm_iff {st : State Server} :
    UniformLogEntriesInTerm st ↔
      ∀ s t : Server, ∀ i j termVal : ℕ,
        InLog st i termVal s → InLog st j termVal t → i ≤ j → InLog st i termVal t := Iff.rfl

/-- Characterization of `CommittedEntryIndexesAreNonZero`. -/
theorem committedEntryIndexesAreNonZero_iff {st : State Server} :
    CommittedEntryIndexesAreNonZero st ↔
      ∀ c ∈ st.committed, 0 < c.index := Iff.rfl

/-- Characterization of `CommittedTermMatchesEntry`. -/
theorem committedTermMatchesEntry_iff {st : State Server} :
    CommittedTermMatchesEntry st ↔
      ∀ c ∈ st.committed, c.entryTerm = c.commitTerm := Iff.rfl

/-- Characterization of `LogsLaterThanCommittedMustHaveCommitted`. -/
theorem logsLaterThanCommittedMustHaveCommitted_iff {st : State Server} :
    LogsLaterThanCommittedMustHaveCommitted st ↔
      ∀ s : Server, ∀ c ∈ st.committed,
        (∃ t ∈ st.log s, c.commitTerm < t) → InLog st c.index c.entryTerm s := Iff.rfl

/-- Characterization of `ActiveConfigsOverlapWithCommittedEntry`. -/
theorem activeConfigsOverlapWithCommittedEntry_iff {st : State Server} :
    ActiveConfigsOverlapWithCommittedEntry st ↔
      ∀ c ∈ st.committed, ∀ s : Server, s ∈ ActiveConfigSet st →
        ∀ Q ∈ Quorums (st.config s), ∃ n ∈ Q, InLog st c.index c.entryTerm n := Iff.rfl

/-- Characterization of `NewerConfigsDisableCommitsInOlderTerm`. -/
theorem newerConfigsDisableCommitsInOlderTerm_iff {st : State Server} :
    NewerConfigsDisableCommitsInOlderTerm st ↔
      ∀ s t : Server, ∀ Q ∈ Quorums (st.config t),
        st.state t = .primary → st.currentTerm t < st.configTerm s →
          ∃ n ∈ Q, st.currentTerm t < st.currentTerm n := Iff.rfl

/-- Characterization of `ConfigsNonEmpty`. -/
theorem configsNonEmpty_iff {st : State Server} :
    ConfigsNonEmpty st ↔ ∀ s : Server, (st.config s).Nonempty := Iff.rfl

/-! ### Congruence Lemmas for Unchanged State Fields -/

/-- `ElectionSafety` is preserved when `state` and `currentTerm` are unchanged. -/
theorem ElectionSafety.congr {st st' : State Server} (h : ElectionSafety st)
    (hstate : st'.state = st.state) (hterm : st'.currentTerm = st.currentTerm) :
    ElectionSafety st' := by
  intro s t hs ht heq
  rw [hstate] at hs ht
  rw [hterm] at heq
  exact h s t hs ht heq

/-- `ConfigVersionAndTermUnique` is preserved when `config`, `configVersion`, and `configTerm`
are unchanged. -/
theorem ConfigVersionAndTermUnique.congr {st st' : State Server} (h : ConfigVersionAndTermUnique st)
    (hcfg : st'.config = st.config) (hver : st'.configVersion = st.configVersion)
    (hct : st'.configTerm = st.configTerm) : ConfigVersionAndTermUnique st' := by
  intro s t hv ht
  rw [hver] at hv
  rw [hct] at ht
  rw [hcfg]
  exact h s t hv ht

/-- `LogEntryInTermImpliesConfigInTerm` is preserved when `log` is unchanged and `configTerm` is
weakly increasing. -/
theorem LogEntryInTermImpliesConfigInTerm.of_log_eq_configTerm_mono {st st' : State Server}
    (h : LogEntryInTermImpliesConfigInTerm st) (hlog : st'.log = st.log)
    (hct : ∀ w : Server, st.configTerm w ≤ st'.configTerm w) :
    LogEntryInTermImpliesConfigInTerm st' := by
  intro u termVal hmem
  rw [hlog] at hmem
  obtain ⟨w, hw⟩ := h u termVal hmem
  exact ⟨w, le_trans hw (hct w)⟩

/-- `PrimaryHasEntriesItCreated` is preserved when `log`, `state`, and `currentTerm` are
unchanged. -/
theorem PrimaryHasEntriesItCreated.congr {st st' : State Server} (h : PrimaryHasEntriesItCreated st)
    (hlog : st'.log = st.log) (hstate : st'.state = st.state)
    (hterm : st'.currentTerm = st.currentTerm) : PrimaryHasEntriesItCreated st' := by
  intro p u hp i hin
  rw [hstate] at hp
  rw [hterm] at hin ⊢
  have hin' := (inLog_congr_log (congrFun hlog u)).mp hin
  exact (inLog_congr_log (congrFun hlog p)).mpr (h p u hp i hin')

/-- `LogMatching` is preserved when `log` is unchanged. -/
theorem LogMatching.congr {st st' : State Server} (h : LogMatching st)
    (hlog : st'.log = st.log) : LogMatching st' := by
  intro u v i termVal hu hv
  have hu' := (inLog_congr_log (congrFun hlog u)).mp hu
  have hv' := (inLog_congr_log (congrFun hlog v)).mp hv
  rw [hlog]
  exact h u v i termVal hu' hv'

/-- `PrimaryTermAtLeastAsLargeAsLogTerms` is preserved when `log`, `state`, and `currentTerm` are
unchanged. -/
theorem PrimaryTermAtLeastAsLargeAsLogTerms.congr {st st' : State Server}
    (h : PrimaryTermAtLeastAsLargeAsLogTerms st)
    (hlog : st'.log = st.log) (hstate : st'.state = st.state)
    (hterm : st'.currentTerm = st.currentTerm) : PrimaryTermAtLeastAsLargeAsLogTerms st' := by
  intro p hp termVal hmem
  rw [hstate] at hp
  rw [hlog] at hmem
  rw [hterm]
  exact h p hp termVal hmem

/-- `TermsOfEntriesGrowMonotonically` is preserved when `log` is unchanged. -/
theorem TermsOfEntriesGrowMonotonically.congr {st st' : State Server}
    (h : TermsOfEntriesGrowMonotonically st) (hlog : st'.log = st.log) :
    TermsOfEntriesGrowMonotonically st' := by
  intro u
  rw [hlog]
  exact h u

/-- `UniformLogEntriesInTerm` is preserved when `log` is unchanged. -/
theorem UniformLogEntriesInTerm.congr {st st' : State Server}
    (h : UniformLogEntriesInTerm st) (hlog : st'.log = st.log) :
    UniformLogEntriesInTerm st' := by
  intro u v i j termVal hu hv hij
  have hu' := (inLog_congr_log (congrFun hlog u)).mp hu
  have hv' := (inLog_congr_log (congrFun hlog v)).mp hv
  exact (inLog_congr_log (congrFun hlog v)).mpr (h u v i j termVal hu' hv' hij)

/-- `CommittedEntryIndexesAreNonZero` is preserved when `committed` is unchanged. -/
theorem CommittedEntryIndexesAreNonZero.congr {st st' : State Server}
    (h : CommittedEntryIndexesAreNonZero st) (hcomm : st'.committed = st.committed) :
    CommittedEntryIndexesAreNonZero st' := by
  intro c hc
  rw [hcomm] at hc
  exact h c hc

/-- `CommittedTermMatchesEntry` is preserved when `committed` is unchanged. -/
theorem CommittedTermMatchesEntry.congr {st st' : State Server}
    (h : CommittedTermMatchesEntry st) (hcomm : st'.committed = st.committed) :
    CommittedTermMatchesEntry st' := by
  intro c hc
  rw [hcomm] at hc
  exact h c hc

/-- `LogsLaterThanCommittedMustHaveCommitted` is preserved when `log` and `committed` are
unchanged. -/
theorem LogsLaterThanCommittedMustHaveCommitted.congr {st st' : State Server}
    (h : LogsLaterThanCommittedMustHaveCommitted st)
    (hlog : st'.log = st.log) (hcomm : st'.committed = st.committed) :
    LogsLaterThanCommittedMustHaveCommitted st' := by
  intro u c hc hex
  rw [hcomm] at hc
  rw [hlog] at hex
  exact (inLog_congr_log (congrFun hlog u)).mpr (h u c hc hex)

/-- `ConfigsNonEmpty` is preserved when `config` is unchanged. -/
theorem ConfigsNonEmpty.congr {st st' : State Server}
    (h : ConfigsNonEmpty st) (hcfg : st'.config = st.config) :
    ConfigsNonEmpty st' := by
  intro u
  rw [hcfg]
  exact h u

/-! ### Bundled Inductive Invariant Structures -/

/-- The self-inductive election and configuration sub-invariant `E₁` (Section 4.3, Figure 4). -/
structure IndE1 (st : State Server) : Prop where
  /-- `ElectionSafety`. -/
  election_safety : ElectionSafety st
  /-- `PrimaryConfigTermEqualToCurrentTerm`. -/
  primary_config_term_eq_current_term : PrimaryConfigTermEqualToCurrentTerm st
  /-- `ConfigVersionAndTermUnique`. -/
  config_version_and_term_unique : ConfigVersionAndTermUnique st
  /-- `PrimaryInTermContainsNewestConfigOfTerm`. -/
  primary_in_term_contains_newest_config_of_term : PrimaryInTermContainsNewestConfigOfTerm st
  /-- `ActiveConfigsOverlap`. -/
  active_configs_overlap : ActiveConfigsOverlap st
  /-- `ActiveConfigsSafeAtTerms`. -/
  active_configs_safe_at_terms : ActiveConfigsSafeAtTerms st

/-- The complete inductive invariant `MRRInd` for *MongoRaftReconfig* (Figure 4). Group `T`
(`TypeOK`) is statically guaranteed by the type `State Server`. -/
structure MRRInd (st : State Server) : Prop where
  /-- Group `E₁`: `ElectionSafety`. -/
  election_safety : ElectionSafety st
  /-- Group `E₁`: `PrimaryConfigTermEqualToCurrentTerm`. -/
  primary_config_term_eq_current_term : PrimaryConfigTermEqualToCurrentTerm st
  /-- Group `E₁`: `ConfigVersionAndTermUnique`. -/
  config_version_and_term_unique : ConfigVersionAndTermUnique st
  /-- Group `E₁`: `PrimaryInTermContainsNewestConfigOfTerm`. -/
  primary_in_term_contains_newest_config_of_term : PrimaryInTermContainsNewestConfigOfTerm st
  /-- Group `E₁`: `ActiveConfigsOverlap`. -/
  active_configs_overlap : ActiveConfigsOverlap st
  /-- Group `E₁`: `ActiveConfigsSafeAtTerms`. -/
  active_configs_safe_at_terms : ActiveConfigsSafeAtTerms st
  /-- Group `L₁`: `LogEntryInTermImpliesConfigInTerm`. -/
  log_entry_in_term_implies_config_in_term : LogEntryInTermImpliesConfigInTerm st
  /-- Group `L₁`: `PrimaryHasEntriesItCreated`. -/
  primary_has_entries_it_created : PrimaryHasEntriesItCreated st
  /-- Group `L₁`: `LogMatching`. -/
  log_matching : LogMatching st
  /-- Group `L₂`: `PrimaryTermAtLeastAsLargeAsLogTerms`. -/
  primary_term_at_least_as_large_as_log_terms : PrimaryTermAtLeastAsLargeAsLogTerms st
  /-- Group `L₂`: `TermsOfEntriesGrowMonotonically`. -/
  terms_of_entries_grow_monotonically : TermsOfEntriesGrowMonotonically st
  /-- Group `L₂`: `UniformLogEntriesInTerm`. -/
  uniform_log_entries_in_term : UniformLogEntriesInTerm st
  /-- Group `C₁`: `CommittedEntryIndexesAreNonZero`. -/
  committed_entry_indexes_are_non_zero : CommittedEntryIndexesAreNonZero st
  /-- Group `C₁`: `CommittedTermMatchesEntry`. -/
  committed_term_matches_entry : CommittedTermMatchesEntry st
  /-- Group `C₂`: `LeaderCompleteness`. -/
  leader_completeness : LeaderCompleteness st
  /-- Group `C₂`: `LogsLaterThanCommittedMustHaveCommitted`. -/
  logs_later_than_committed_must_have_committed : LogsLaterThanCommittedMustHaveCommitted st
  /-- Group `C₂`: `ActiveConfigsOverlapWithCommittedEntry`. -/
  active_configs_overlap_with_committed_entry : ActiveConfigsOverlapWithCommittedEntry st
  /-- Group `C₂`: `NewerConfigsDisableCommitsInOlderTerm`. -/
  newer_configs_disable_commits_in_older_term : NewerConfigsDisableCommitsInOlderTerm st
  /-- Group `N`: `ConfigsNonEmpty`. -/
  configs_non_empty : ConfigsNonEmpty st

/-- Extract the `E₁` sub-invariant from `MRRInd`. -/
theorem MRRInd.toIndE1 {st : State Server} (h : MRRInd st) : IndE1 st where
  election_safety := h.election_safety
  primary_config_term_eq_current_term := h.primary_config_term_eq_current_term
  config_version_and_term_unique := h.config_version_and_term_unique
  primary_in_term_contains_newest_config_of_term :=
    h.primary_in_term_contains_newest_config_of_term
  active_configs_overlap := h.active_configs_overlap
  active_configs_safe_at_terms := h.active_configs_safe_at_terms

/-- Assemble `MRRInd` from its `E₁` sub-invariant and the remaining thirteen conjuncts of groups
`L₁`, `L₂`, `C₁`, `C₂`, and `N`. -/
theorem MRRInd.ofIndE1 {st : State Server} (hE1 : IndE1 st)
    (hLogCfg : LogEntryInTermImpliesConfigInTerm st)
    (hPrimEntries : PrimaryHasEntriesItCreated st)
    (hLogMatch : LogMatching st)
    (hPrimTerm : PrimaryTermAtLeastAsLargeAsLogTerms st)
    (hMono : TermsOfEntriesGrowMonotonically st)
    (hUnif : UniformLogEntriesInTerm st)
    (hIdxPos : CommittedEntryIndexesAreNonZero st)
    (hCommMatch : CommittedTermMatchesEntry st)
    (hLC : LeaderCompleteness st)
    (hLogsLater : LogsLaterThanCommittedMustHaveCommitted st)
    (hActComm : ActiveConfigsOverlapWithCommittedEntry st)
    (hNewerDis : NewerConfigsDisableCommitsInOlderTerm st)
    (hNonEmpty : ConfigsNonEmpty st) : MRRInd st where
  election_safety := hE1.election_safety
  primary_config_term_eq_current_term := hE1.primary_config_term_eq_current_term
  config_version_and_term_unique := hE1.config_version_and_term_unique
  primary_in_term_contains_newest_config_of_term :=
    hE1.primary_in_term_contains_newest_config_of_term
  active_configs_overlap := hE1.active_configs_overlap
  active_configs_safe_at_terms := hE1.active_configs_safe_at_terms
  log_entry_in_term_implies_config_in_term := hLogCfg
  primary_has_entries_it_created := hPrimEntries
  log_matching := hLogMatch
  primary_term_at_least_as_large_as_log_terms := hPrimTerm
  terms_of_entries_grow_monotonically := hMono
  uniform_log_entries_in_term := hUnif
  committed_entry_indexes_are_non_zero := hIdxPos
  committed_term_matches_entry := hCommMatch
  leader_completeness := hLC
  logs_later_than_committed_must_have_committed := hLogsLater
  active_configs_overlap_with_committed_entry := hActComm
  newer_configs_disable_commits_in_older_term := hNewerDis
  configs_non_empty := hNonEmpty

end Conjuncts

section Initiation

variable {Server : Type*}

/-- Initiation for the `E₁` sub-invariant: every initial state satisfies `IndE1`. -/
theorem indE1_init {st : State Server} (hinit : MRRInit st) : IndE1 st := by
  obtain ⟨initConfig, _, _, _, hterm, hstate, hcfg, _, hcterm⟩ := mrrInit_iff.mp hinit
  refine
    { election_safety := ?_
      primary_config_term_eq_current_term := ?_
      config_version_and_term_unique := ?_
      primary_in_term_contains_newest_config_of_term := ?_
      active_configs_overlap := ?_
      active_configs_safe_at_terms := ?_ }
  · intro s _ hs
    rw [hstate] at hs
    cases hs
  · intro s hs
    rw [hstate] at hs
    cases hs
  · intro s t _ _
    rw [hcfg]
  · intro p _ hp
    rw [hstate] at hp
    cases hp
  · intro s t _ _
    rw [hcfg]
    exact quorumsOverlap_self initConfig
  · intro s t _ Q hQ
    obtain ⟨n, hn⟩ := quorum_nonempty hQ
    exact ⟨n, hn, by rw [hcterm, hterm]⟩

/-- **Lemma 1a (`eq:ind:initiation`)**: Every initial state of *MongoRaftReconfig* satisfies the
inductive invariant `MRRInd`. -/
theorem mrrInd_init {st : State Server} (hinit : MRRInit st) : MRRInd st := by
  have hE1 := indE1_init hinit
  obtain ⟨initConfig, hne, hlog, hcomm, _, hstate, hcfg, _, _⟩ := mrrInit_iff.mp hinit
  refine
    { election_safety := hE1.election_safety
      primary_config_term_eq_current_term := hE1.primary_config_term_eq_current_term
      config_version_and_term_unique := hE1.config_version_and_term_unique
      primary_in_term_contains_newest_config_of_term :=
        hE1.primary_in_term_contains_newest_config_of_term
      active_configs_overlap := hE1.active_configs_overlap
      active_configs_safe_at_terms := hE1.active_configs_safe_at_terms
      log_entry_in_term_implies_config_in_term := ?_
      primary_has_entries_it_created := ?_
      log_matching := ?_
      primary_term_at_least_as_large_as_log_terms := ?_
      terms_of_entries_grow_monotonically := ?_
      uniform_log_entries_in_term := ?_
      committed_entry_indexes_are_non_zero := ?_
      committed_term_matches_entry := ?_
      leader_completeness := ?_
      logs_later_than_committed_must_have_committed := ?_
      active_configs_overlap_with_committed_entry := ?_
      newer_configs_disable_commits_in_older_term := ?_
      configs_non_empty := ?_ }
  · intro s t ht
    rw [hlog] at ht
    cases ht
  · intro p _ hp
    rw [hstate] at hp
    cases hp
  · intro s _ _ _ hs
    have hmem := inLog_mem_log hs
    rw [hlog] at hmem
    cases hmem
  · intro p hp
    rw [hstate] at hp
    cases hp
  · intro s
    rw [hlog]
    exact List.Pairwise.nil
  · intro s _ _ _ _ hs
    have hmem := inLog_mem_log hs
    rw [hlog] at hmem
    cases hmem
  · intro c hc
    rw [hcomm] at hc
    cases hc
  · intro c hc
    rw [hcomm] at hc
    cases hc
  · rw [leaderCompleteness_iff]
    intro _ c hc
    rw [hcomm] at hc
    cases hc
  · intro _ c hc
    rw [hcomm] at hc
    cases hc
  · intro c hc
    rw [hcomm] at hc
    cases hc
  · intro _ t _ _ ht
    rw [hstate] at ht
    cases ht
  · intro s
    rw [hcfg]
    exact hne

end Initiation

section StructuralLemmas

variable {Server : Type*}

/-- If `ConfigQuorumCheck st s` holds, then `s` is in `ActiveConfigSet st`. -/
theorem active_of_configQuorumCheck {st : State Server} {s : Server}
    (hcqc : ConfigQuorumCheck st s) : s ∈ ActiveConfigSet st := by
  obtain ⟨Q, hQ, hall⟩ := configQuorumCheck_iff.mp hcqc
  rw [mem_activeConfigSet_iff]
  refine ⟨Q, hQ, fun n hn ↦ ?_⟩
  obtain ⟨hv, ht⟩ := hall n hn
  exact newerOrEqualConfig_iff.mpr (Or.inr ⟨ht.symm, le_of_eq hv⟩)

/-- Under `ActiveConfigsSafeAtTerms`, if `s` is active and satisfies `TermQuorumCheck st s`, then
every server's `configTerm` is at most `st.currentTerm s`. -/
theorem configTerm_le_of_termQuorumCheck {st : State Server} {s : Server}
    (hsafe : ActiveConfigsSafeAtTerms st) (hact : s ∈ ActiveConfigSet st)
    (htqc : TermQuorumCheck st s) (u : Server) : st.configTerm u ≤ st.currentTerm s := by
  obtain ⟨Q, hQ, hall⟩ := termQuorumCheck_iff.mp htqc
  obtain ⟨n, hnQ, hle⟩ := hsafe u s hact Q hQ
  rw [hall n hnQ] at hle
  exact hle

/-- Under `IndE1`, when primary `p` satisfies `ConfigQuorumCheck` and `TermQuorumCheck`, `p` holds
the newest configuration across all servers in the system. -/
theorem IndE1.reconfig_primary_newest {st : State Server} (hE1 : IndE1 st) {p : Server}
    (hprim : st.state p = .primary) (hcqc : ConfigQuorumCheck st p) (htqc : TermQuorumCheck st p)
    (u : Server) : NewerOrEqualConfig st p u := by
  have hp_act : p ∈ ActiveConfigSet st := active_of_configQuorumCheck hcqc
  have hterm_le : st.configTerm u ≤ st.currentTerm p :=
    configTerm_le_of_termQuorumCheck hE1.active_configs_safe_at_terms hp_act htqc u
  have hct_eq : st.configTerm p = st.currentTerm p :=
    hE1.primary_config_term_eq_current_term p hprim
  rw [newerOrEqualConfig_iff]
  by_cases heq : st.configTerm u = st.currentTerm p
  · exact Or.inr ⟨hct_eq.trans heq.symm,
      hE1.primary_in_term_contains_newest_config_of_term p u hprim heq⟩
  · exact Or.inl (by omega)

/-- Under `IndE1`, when primary `p` satisfies `ConfigQuorumCheck` and `TermQuorumCheck`, every
active server `t ∈ ActiveConfigSet st` has the exact same `(configTerm, configVersion, config)`
as `p`. -/
theorem IndE1.reconfig_active_eq {st : State Server} (hE1 : IndE1 st) {p t : Server}
    (hprim : st.state p = .primary) (hcqc : ConfigQuorumCheck st p) (htqc : TermQuorumCheck st p)
    (ht_act : t ∈ ActiveConfigSet st) :
    st.configTerm t = st.configTerm p ∧
      st.configVersion t = st.configVersion p ∧
      st.config t = st.config p := by
  have hp_act : p ∈ ActiveConfigSet st := active_of_configQuorumCheck hcqc
  have hnewer_eq : NewerOrEqualConfig st p t :=
    hE1.reconfig_primary_newest hprim hcqc htqc t
  have hnot_strict : ¬ NewerConfig st p t := by
    intro hstrict
    obtain ⟨Qp, hQp, hallp⟩ := configQuorumCheck_iff.mp hcqc
    obtain ⟨Qt, hQt, hallt⟩ := mem_activeConfigSet_iff.mp ht_act
    obtain ⟨n, hnQt, hnQp⟩ := (hE1.active_configs_overlap t p ht_act hp_act).exists_mem hQt hQp
    obtain ⟨hnv, hnt⟩ := hallp n hnQp
    have htn : NewerOrEqualConfig st t n := hallt n hnQt
    rw [newerOrEqualConfig_iff, hnv, hnt] at htn
    rw [newerConfig_iff] at hstrict
    rcases hstrict with h1 | ⟨heq1, hv1⟩ <;> rcases htn with h2 | ⟨heq2, hv2⟩ <;> omega
  have htn_eq : st.configTerm t = st.configTerm p ∧ st.configVersion t = st.configVersion p := by
    rw [newerOrEqualConfig_iff] at hnewer_eq
    rw [newerConfig_iff] at hnot_strict
    rcases hnewer_eq with hlt | ⟨heq, hle⟩
    · exact False.elim (hnot_strict (Or.inl hlt))
    · by_cases hv : st.configVersion t = st.configVersion p
      · exact ⟨heq.symm, hv⟩
      · exact False.elim (hnot_strict (Or.inr ⟨heq, by omega⟩))
  exact ⟨htn_eq.1, htn_eq.2, hE1.config_version_and_term_unique t p htn_eq.2 htn_eq.1⟩

/-- If `Q ∈ Quorums (st.config s)` and every voter in `Q` has configuration no newer than `s`,
then `s ∈ ActiveConfigSet st`. -/
theorem active_of_voting_quorum {st : State Server} {s : Server} {Q : Finset Server}
    (hQ : Q ∈ Quorums (st.config s)) (hvote : ∀ v ∈ Q, NewerOrEqualConfig st s v) :
    s ∈ ActiveConfigSet st :=
  mem_activeConfigSet_iff.mpr ⟨Q, hQ, hvote⟩

/-- Under `ActiveConfigsSafeAtTerms`, a candidate `s` with a valid voting quorum `Q` in
`BecomeLeader(s, Q)` has `newTerm = st.currentTerm s + 1` strictly greater than every server's
`configTerm`. -/
theorem configTerm_lt_of_voting_quorum {st : State Server} {s : Server} {Q : Finset Server}
    (hsafe : ActiveConfigsSafeAtTerms st)
    (hQ : Q ∈ Quorums (st.config s))
    (hterm : ∀ v ∈ Q, st.currentTerm v < st.currentTerm s + 1)
    (hvote : ∀ v ∈ Q, NewerOrEqualConfig st s v)
    (u : Server) : st.configTerm u < st.currentTerm s + 1 := by
  have hs_act : s ∈ ActiveConfigSet st := active_of_voting_quorum hQ hvote
  obtain ⟨n, hnQ, hle⟩ := hsafe u s hs_act Q hQ
  have hlt := hterm n hnQ
  omega

/-- Under `MRRInd`, when `BecomeLeader(s, Q)` is enabled, every entry in every server's log has
term strictly less than `st.currentTerm s + 1`. -/
theorem MRRInd.log_term_lt_of_voting_quorum {st : State Server} (hInd : MRRInd st)
    {s : Server} {Q : Finset Server}
    (hQ : Q ∈ Quorums (st.config s))
    (hterm : ∀ v ∈ Q, st.currentTerm v < st.currentTerm s + 1)
    (hvote : ∀ v ∈ Q, NewerOrEqualConfig st s v)
    {u : Server} {t : ℕ} (ht : t ∈ st.log u) : t < st.currentTerm s + 1 := by
  obtain ⟨w, hw⟩ := hInd.log_entry_in_term_implies_config_in_term u t ht
  have hlt := configTerm_lt_of_voting_quorum hInd.active_configs_safe_at_terms hQ hterm hvote w
  omega

/-- Under `TermsOfEntriesGrowMonotonically`, indices are ordered by their entry terms: if
`i ≤ j` and both are valid 0-based indices of `st.log s`, then `(st.log s)[i] ≤ (st.log s)[j]`. -/
theorem pairwise_getElem_le {l : List ℕ} (hp : l.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hle : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt

/-- Under `TermsOfEntriesGrowMonotonically`, every entry in `st.log s` has term at most
`lastTerm (st.log s)`. -/
theorem inLog_le_lastTerm {st : State Server}
    (hmono : TermsOfEntriesGrowMonotonically st) {s : Server} {i t : ℕ}
    (h : InLog st i t s) : t ≤ lastTerm (st.log s) := by
  obtain ⟨hlt, heq⟩ := inLog_getElem h
  have hpos : 0 < (st.log s).length := by omega
  rw [lastTerm_eq_getElem hpos, ← heq]
  exact pairwise_getElem_le (hmono s) hlt (by omega) (by omega)

/-- Under `MRRInd`, a primary executing `CommitEntry(s, Q, ind)` cannot be strictly behind any
server's `configTerm`. -/
theorem MRRInd.commitEntry_configTerm_le {st : State Server} (hInd : MRRInd st)
    {s : Server} {Q : Finset Server}
    (hprim : st.state s = .primary) (hQ : Q ∈ Quorums (st.config s))
    (hQterm : ∀ t ∈ Q, st.currentTerm t = st.currentTerm s) (u : Server) :
    st.configTerm u ≤ st.currentTerm s := by
  by_contra hgt
  have hlt : st.currentTerm s < st.configTerm u := by omega
  obtain ⟨n, hnQ, hn_gt⟩ :=
    hInd.newer_configs_disable_commits_in_older_term u s Q hQ hprim hlt
  have heq := hQterm n hnQ
  omega

/-- Under `MRRInd`, a primary executing `CommitEntry(s, Q, ind)` belongs to `ActiveConfigSet st`. -/
theorem MRRInd.commitEntry_primary_active {st : State Server} (hInd : MRRInd st)
    {s : Server} {Q : Finset Server}
    (hprim : st.state s = .primary) (hQ : Q ∈ Quorums (st.config s))
    (hQterm : ∀ t ∈ Q, st.currentTerm t = st.currentTerm s) :
    s ∈ ActiveConfigSet st := by
  rw [mem_activeConfigSet_iff]
  refine ⟨Q, hQ, fun n hnQ ↦ ?_⟩
  have hct_le : st.configTerm n ≤ st.currentTerm s :=
    hInd.commitEntry_configTerm_le hprim hQ hQterm n
  have hct_s : st.configTerm s = st.currentTerm s :=
    hInd.primary_config_term_eq_current_term s hprim
  rw [newerOrEqualConfig_iff]
  by_cases heq : st.configTerm n = st.currentTerm s
  · exact Or.inr ⟨hct_s.trans heq.symm,
      hInd.primary_in_term_contains_newest_config_of_term s n hprim heq⟩
  · exact Or.inl (by omega)

/-- Under `LogMatching`, `GetEntries s t` appends an entry so that `st'.log s` is a prefix of
`st.log t` of length `(st.log s).length + 1`. -/
theorem logMatching_getEntries_prefix [DecidableEq Server] {st st' : State Server}
    (hlm : LogMatching st) {s t : Server} (hget : GetEntries s t st st') :
    st'.log s = (st.log t).take ((st.log s).length + 1) := by
  obtain ⟨_, hlen, hmatch, e, he, hst'⟩ := getEntries_iff.mp hget
  have hlogs : st'.log s = st.log s ++ [e] := by
    rw [hst']
    simp only [Function.update_self]
  have hpre_s : st.log s = (st.log t).take (st.log s).length := by
    by_cases h0 : (st.log s).length = 0
    · have hnil : st.log s = [] := List.eq_nil_of_length_eq_zero h0
      simp only [hnil, List.length_nil, List.take_zero]
    · have hpos : 0 < (st.log s).length := by omega
      have hmt : (st.log t)[(st.log s).length - 1]? = some (lastTerm (st.log s)) := hmatch hpos
      have hin_s : InLog st (st.log s).length (lastTerm (st.log s)) s := inLog_lastTerm hpos
      have hin_t : InLog st (st.log s).length (lastTerm (st.log s)) t :=
        inLog_iff.mpr ⟨hpos, hmt⟩
      have htake := hlm s t (st.log s).length (lastTerm (st.log s)) hin_s hin_t
      rw [List.take_length] at htake
      exact htake
  rw [hlogs, List.take_add_one, he, Option.toList_some]
  exact congrArg (· ++ [e]) hpre_s

/-- Under `MRRInd`, `RollbackEntries s t` never removes a committed entry from `s`'s log. -/
theorem MRRInd.rollback_preserves_committed [DecidableEq Server] {st st' : State Server}
    (hInd : MRRInd st) {s t : Server} (hrb : RollbackEntries s t st st')
    {c : CommittedEntry} (hc : c ∈ st.committed) (hin : InLog st c.index c.entryTerm s) :
    InLog st' c.index c.entryTerm s := by
  obtain ⟨_, hpos, hlt_last, hnot_match, hst'⟩ := rollbackEntries_iff.mp hrb
  have hlog' : st'.log s = (st.log s).dropLast := by
    rw [hst']
    simp only [Function.update_self]
  rw [inLog_dropLast_iff hlog']
  refine ⟨hin, ?_⟩
  have hle : c.index ≤ (st.log s).length := inLog_le_length hin
  by_contra hge
  have heq_len : c.index = (st.log s).length := by omega
  have hterm_eq : c.entryTerm = lastTerm (st.log s) := by
    have hin_last : InLog st (st.log s).length (lastTerm (st.log s)) s := inLog_lastTerm hpos
    rw [heq_len] at hin
    exact inLog_term_unique hin hin_last
  have hct_eq : c.entryTerm = c.commitTerm := hInd.committed_term_matches_entry c hc
  have hpos_t : 0 < (st.log t).length := by
    by_contra h0
    have hnil : st.log t = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, lastTerm_nil] at hlt_last
    omega
  have hex_gt : ∃ termVal ∈ st.log t, c.commitTerm < termVal :=
    ⟨lastTerm (st.log t), inLog_mem_log (inLog_lastTerm hpos_t), by omega⟩
  have hin_t : InLog st c.index c.entryTerm t :=
    hInd.logs_later_than_committed_must_have_committed t c hc hex_gt
  have hle_t : (st.log s).length ≤ (st.log t).length := heq_len ▸ inLog_le_length hin_t
  have hget_t : (st.log t)[(st.log s).length - 1]? = some (lastTerm (st.log s)) := by
    rw [← heq_len, ← hterm_eq]
    exact (inLog_iff.mp hin_t).2
  exact hnot_match ⟨hle_t, hget_t⟩

end StructuralLemmas

end Papers.arxiv_2109_11987
