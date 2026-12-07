# Modelling the Raft Distributed Consensus Protocol in mCRL2 (`arXiv:2403.18916`)

Lean 4 (`v4.36.0`) formalization of the mCRL2 Raft consensus model, modal μ-calculus safety and liveness specifications, Table 1 verification results, Section 4 strong bisimulation equivalence, and Section 5 non-inevitability results from Parth Bora, Pham Duc Minh, and Tim A. C. Willemse, *"Modelling the Raft Distributed Consensus Protocol in mCRL2"* (`arXiv:2403.18916`, EPTCS 399 / MARS 2024).

## Source & Attribution

- **Title**: *Modelling the Raft Distributed Consensus Protocol in mCRL2*
- **Author(s)**: Parth Bora, Pham Duc Minh, Tim A. C. Willemse
- **Copyright**: Copyright © 2024 Parth Bora, Pham Duc Minh, Tim A. C. Willemse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18916 (`arXiv:2403.18916`); DOI: https://doi.org/10.4204/EPTCS.399.4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2403_18916` and build on canonical `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`, `Cslib.Foundations.Semantics.LTS.Bisimulation`) and Mathlib fixed-point theory (`Mathlib.Order.FixedPoints`). All theorems are proved unconditionally for arbitrary finite cluster configurations `cfg : RaftConfig` (as well as instantiated across all eight Table 1 benchmark configurations `table1Configs`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_18916.lean` | Public package entrypoint re-exporting all public modules below. |
| `Papers/arxiv_2403_18916/MuCalculus.lean` | First-order modal μ-calculus with data and PDL regular modalities (`boxAction`, `diamondAction`, `boxLabel`, `diamondLabel`, `boxAny`, `diamondAny`, `boxStar`, `diamondStar`, `muParam`, `nuParam`) over `Cslib.LTS`, fixed-point characterizations (`boxStar_eq_gfp`, `diamondStar_eq_lfp`), and strong bisimulation invariance (`boxStar_bisim_iff`, `diamondStar_bisim_iff`). |
| `Papers/arxiv_2403_18916/Defs.lean` | Complete operational semantics of `Client \|\| Node(0) \|\| ... \|\| Node(N-1) \|\| Network` as `raftLTS : Cslib.LTS GlobalState Action` (`RaftStep`), recursive `createRequestVoteSet`/`createAppendEntriesSet`, `findMaxAgreeIndex`, `isAdvanceCommitIndexOk`, Section 3 modal μ-calculus formulas, and Table 1 configurations (`table1Config1`–`table1Config8`). |
| `Papers/arxiv_2403_18916/Safety.lean` | Public safety theorems proved via a two-layer proof-level history invariant (`SafetyInv`, `SafetyCoreStep`, `SafetyCommit`, imported privately): Leader Append-Only, Election Safety, `maxTerm ≤ 1` bound, Log Matching, Leader Completeness, and State Machine Safety. |
| `Papers/arxiv_2403_18916/Liveness.lean` | Weak liveness theorems (Leader Reachability, Two Distinct Leaders iff `2 ≤ maxTerm`, Alternating Leaders LFP, State Machine Safety Liveness) and simultaneous verification across all 8 Table 1 configurations (`table1_all_properties_hold`). |
| `Papers/arxiv_2403_18916/Counterexamples.lean` | Reachable counterexample on `table1Config5` refuting the literal 0-indexed reading `log1.index` of Leader Completeness, plus non-inevitability of leader election from finite `maxTerm`, crashes, and message loss. |
| `Papers/arxiv_2403_18916/Bisimulation.lean` | Section 4 mCRL2 modelling-style process LTSs (3 states / 6 transitions, 2 states / 4 transitions, 1 state / 2 transitions), exact state/transition cardinalities, and `Cslib.LTS.Bisimilarity` proofs. |

## Formalized Results Mapped to `main.tex`

| Paper Reference (`arXiv:2403.18916`) | Lean Declaration (`Papers.arxiv_2403_18916.*`) | Summary |
| :--- | :--- | :--- |
| §2 (`main.tex:155–429`) | `raftLTS`, `RaftStep`, `createRequestVoteSet`, `createAppendEntriesSet`, `findMaxAgreeIndex` | Exact `Cslib.LTS` semantics of the mCRL2 Raft cluster (finite network buffer, optional lossy network, optional crash/resume with persistent `(currentTerm, votedFor, log)`). |
| §2.4, Table 1 (`main.tex:445–456`) | `table1Config1`–`table1Config8`, `table1Configs`, `table1_all_properties_hold` | All 8 Table 1 configurations satisfy every safety and liveness property (with Two Distinct Leaders holding iff `2 ≤ maxTerm`). |
| §3, Leader Append-Only (`main.tex:480–484`) | `leader_append_only` | A leader never overwrites or deletes entries in its own log (`(s.nodes u).log <+: (s'.nodes u).log` along any transition preserving leadership). |
| §3, Election Safety (`main.tex:485–498`) | `election_safety` | `initState cfg ∈ electionSafetyFormula cfg` for every `cfg : RaftConfig`. |
| §3, Leader Reachability (`main.tex:501–505`) | `leader_reachable` | `initState cfg ∈ leaderReachableFormula cfg` whenever `2 ≤ N ≤ NetworkSize` and `1 ≤ MaxTerm`. |
| §3, Two Distinct Leaders (`main.tex:507–511`) | `not_two_distinct_leaders_of_maxTerm_le_one`, `two_distinct_leaders_of_two_terms`, `two_distinct_leaders_iff` | `initState cfg ∈ twoDistinctLeadersFormula cfg ↔ 2 ≤ cfg.maxTerm` whenever `2 ≤ N ≤ NetworkSize`. |
| §3, Alternating Leaders LFP (`main.tex:515–520`) | `alternatingLeadersOp`, `alternatingLeadersFormula`, `alternating_leaders_lfp` | `initState cfg ∈ alternatingLeadersFormula cfg` for every `cfg.maxTerm : ℕ` whenever `2 ≤ N ≤ NetworkSize`. |
| §3, Log Matching (`main.tex:522–539`) | `log_matching_full`, `log_matching` | Both full 0-indexed prefix agreement (`slice(_, 0, index + 1)`, under matching entry terms) and the paper's literal `slice(_, 1, index + 1)` formula hold for every `cfg : RaftConfig`. |
| §3, Leader Completeness (`main.tex:541–556`) | `leader_completeness`, `literal_zero_indexed_leader_completeness_false` | 1-indexed Leader Completeness (`log1[index - 1]? = log2[index - 1]? = some e ∧ e ∈ log2`) holds for every `cfg : RaftConfig`; the literal 0-indexed reading `log1[index]?` fails on `table1Config5` (see below). |
| §3, State Machine Safety (`main.tex:557–576`) | `state_machine_safety_full`, `state_machine_safety` | Both full 0-indexed committed prefix agreement (`slice(_, 0, commitIndex1)`) and the paper's literal `slice(_, 1, commitIndex1)` formula hold for every `cfg : RaftConfig`. |
| §3, State Machine Safety Liveness (`main.tex:578–587`) | `state_machine_safety_liveness` | `initState cfg ∈ stateMachineSafetyLivenessFormula cfg` whenever `2 ≤ N ≤ NetworkSize`, `1 ≤ C`, and `1 ≤ MaxTerm`. |
| §4, Modelling Style & Bisimulation (`main.tex:606–625`) | `example1LinearLTS`, `example1DirectLTS`, `example2ReducedLTS`, `card_example1LinearState`, `card_example1LinearLTS_transitions`, `card_example2ReducedLTS_states`, `card_example2ReducedLTS_transitions`, `example1Linear_bisimilar_example2Reduced`, `example1Direct_bisimilar_example2Reduced`, `example1Linear_bisimilar_example1Direct`, `example1Linear_boxStar_iff_example2Reduced`, `example1Linear_diamondStar_iff_example2Reduced` | Exact state/transition counts (`3/6`, `2/4`, `1/2`), strong bisimilarity (`Cslib.LTS.Bisimilarity`) across all three LTSs, and modal μ-calculus invariance. |
| §5, Non-Inevitability of Leader Election (`main.tex:652–655`) | `not_always_leader_reachable`, `leaderless_crash_cycle`, `leaderless_lossy_cycle` | Refutation of `[true*] ⟨true*⟩ leader` for every `cfg : RaftConfig` (finite `MaxTerm`), plus arbitrarily long leader-free cycles under crashes (`crashing = true`) and message loss (`lossy = true`). |

## Formalization Notes

Three Section 3 modal μ-calculus formulas in `main.tex` (`arXiv:2403.18916`) mix mCRL2's 0-based list indexing with Raft's 1-based log/commit indexing:

1. **Leader Completeness (`main.tex:548-555`, `arXiv:2403.18916`)**: The action `advanceCommitIndex(currentCommitIndex, nextCommitIndex, term1, log1)` reports 1-based commit indices (`currentCommitIndex < index ≤ nextCommitIndex`), so the committed entries of `log1` occupy 0-based positions `index - 1`. In the displayed formula (`main.tex:552`), the membership check is written `(log1 . index) in log2`. Under 0-based list indexing, `log1 . index` addresses position `index` rather than `index - 1` (which is out of bounds when `index = #log1`, and addresses an uncommitted entry when `index < #log1`).
   - We prove the intended 1-based Leader Completeness property unconditionally for all configurations in `Papers.arxiv_2403_18916.leader_completeness` (`log1[index - 1]? = some e ∧ log2[index - 1]? = some e ∧ e ∈ log2`).
   - We also prove a concrete reachable counterexample to the literal 0-based reading (`Papers.arxiv_2403_18916.literalZeroIndexedLeaderCompletenessFormula`) on `table1Config5` (3 nodes, 2 client commands, 2 terms, reliable network, no crashes) in `Papers.arxiv_2403_18916.literal_zero_indexed_leader_completeness_false`: node `0` is elected leader in term `1`, appends commands `1` and `2`, replicates entry `1` to a majority and fires `advanceCommitIndex 0 1 1 [⟨1, 1⟩, ⟨1, 2⟩]`, after which node `1` wins term `2` with log `[⟨1, 1⟩]`; at `index = 1`, `log1[1]? = some ⟨1, 2⟩` is strictly in-bounds yet absent from `log2`.
2. **Log Matching (`main.tex:529-536`, `arXiv:2403.18916`)**: The displayed formula checks `slice(log1, 1, index + 1) == slice(log2, 1, index + 1)`, which starts at 0-based offset `1` rather than `0`. We prove both the full 0-based prefix property `Papers.arxiv_2403_18916.log_matching_full` (`slice(_, 0, index + 1)`, assuming only matching terms at `index`) and the literal `slice(_, 1, index + 1)` statement `Papers.arxiv_2403_18916.log_matching`.
3. **State Machine Safety (`main.tex:564-573`, `arXiv:2403.18916`)**: Similarly, the displayed formula checks `slice(log1, 1, commitIndex1) == slice(log2, 1, commitIndex1)`, omitting 0-based index `0` (and reducing to `[] == []` when `commitIndex1 = 1`). We prove both the full 0-based committed prefix property `Papers.arxiv_2403_18916.state_machine_safety_full` (`slice(_, 0, commitIndex1)`) and the literal `slice(_, 1, commitIndex1)` statement `Papers.arxiv_2403_18916.state_machine_safety`.
