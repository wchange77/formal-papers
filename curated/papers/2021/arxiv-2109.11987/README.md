# Formal Verification of a Distributed Dynamic Reconfiguration Protocol (`arXiv:2109.11987`)

Lean 4 (`v4.36.0`) formalization of the *MongoRaftReconfig* distributed dynamic reconfiguration
protocol, its 20-conjunct inductive invariant `MRRInd`, and machine-checked proofs of
*Leader Completeness* and *State Machine Safety*, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) over `Cslib.LTS` and `Cslib.ωSequence`.

## Source & Attribution

- **Title**: *Formal Verification of a Distributed Dynamic Reconfiguration Protocol*
- **Author(s)**: William Schultz, Ian Dardik, Stavros Tripakis
- **Copyright**: Copyright © 2021 William Schultz, Ian Dardik, Stavros Tripakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11987 (`arXiv:2109.11987`); DOI: https://doi.org/10.1145/3497775.3503688
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

*MongoRaftReconfig* extends MongoDB's Raft-based static replication protocol with logless dynamic
reconfiguration, ordering configurations lexicographically by `(configTerm, configVersion)` and
coupling reconfiguration safety with term, configuration, and oplog commitment quorum checks.

This formalization models the protocol transition system over `Cslib.LTS` and infinite TLA+
behaviors over `Cslib.ωSequence`, proves that the 6-conjunct election/configuration block `E₁`
is independently inductive (Section 4.3), proves full initiation and consecution for `MRRInd`
across all eight protocol actions (Lemma 1), and derives both *Leader Completeness* (Lemma 2,
Theorem 1) and *State Machine Safety* (Lemma 3, Theorem 2), along with an unconditional
4-server execution witness exercising all eight protocol actions.

## Module Structure

- `Papers/arxiv_2109_11987/Spec.lean`: State variables (`State`, statically enforcing Figure 2
  `TypeOK`), `ServerState`, `CommittedEntry`, majority quorums (`Quorums`, `QuorumsOverlap`),
  1-based log predicates (`InLog`, `lastTerm`, `LogUpToDate`), configuration ordering
  (`NewerConfig`, `NewerOrEqualConfig`, `ConfigDisabled`, `ActiveConfigSet`), all eight protocol
  actions (`ClientRequest`, `GetEntries`, `RollbackEntries`, `CommitEntry`, `SendConfig`,
  `Reconfig`, `BecomeLeader`, `UpdateTerms`), `mrrLTS : Cslib.LTS`, `MRRSpec`, `LeaderCompleteness`,
  and `StateMachineSafety`.
- `Papers/arxiv_2109_11987/Invariant.lean`: All 19 semantic conjuncts of `MRRInd` (Figure 4),
  the self-inductive `E₁` sub-invariant `IndE1`, initiation (`indE1_init`, `mrrInd_init`), and
  reusable structural lemmas for consecution.
- `Papers/arxiv_2109_11987/ConfigActions.lean`: Consecution of `IndE1` and `MRRInd` under
  `SendConfig`, `Reconfig`, `BecomeLeader`, and `UpdateTerms`.
- `Papers/arxiv_2109_11987/LogActions.lean`: Consecution of `IndE1` and `MRRInd` under
  `ClientRequest`, `GetEntries`, `RollbackEntries`, and `CommitEntry`.
- `Papers/arxiv_2109_11987/Safety.lean`: Combined inductive invariance (`indE1_is_inductive_invariant`,
  `mrrInd_is_inductive_invariant`), `Cslib.LTS` invariants (`mrrInd_trInv`, `mrrInd_mtrInv`),
  `CommitsAreLogEntries`, Lemmas 2–3, Theorems 1–2, `Cslib.LTS.CanReach` corollaries, and the
  non-degenerate 4-server execution witness (`nonvacuity_execution_witness`).
- `Papers/arxiv_2109_11987.lean`: Top-level re-export module.

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2109_11987.*`) |
| :--- | :--- |
| Figure 2 (`fig:mrr-state-vars`, `TypeOK`) | `ServerState`, `CommittedEntry`, `State` |
| Figure 3 (`fig:mrr-tla-next`, `MRRNext`) | `Action`, `ActionStep`, `MRRNext`, `mrrLTS` |
| Definition 1 (`def:leader-completeness`, L307) | `LeaderCompleteness` |
| Definition 2 (`def:state-machine-safety`, L316) | `StateMachineSafety`, `stateMachineSafety_term_eq` |
| Definition 3 (`MRRSpec`, L333) | `MRRInit`, `MRRNextOrStutter`, `Always`, `MRRSpec`, `mrrSpec_iff_omegaExecution` |
| Figure 4 (`fig:inductive-invariant`, `MRRInd`) | `IndE1`, `MRRInd` (and all 19 named conjunct predicates) |
| Section 4.3 (`E₁` self-inductiveness, L475) | `indE1_is_inductive_invariant`, `spec_implies_electionSafety` |
| Lemma 1 (`lemma:ind-is-inductive-inv`, L592) | `mrrInd_init`, `mrrInd_next`, `mrrInd_is_inductive_invariant` |
| Lemma 2 (`lemma:ind-implies-lc`, L668) | `mrrInd_implies_leaderCompleteness` |
| Section 5.2 / Figure 5 (`CommitsAreLogEntries`) | `commits_are_log_entries` |
| Lemma 3 (`lemma:ind-implies-sms`, L674, Fig. 5) | `mrrInd_implies_stateMachineSafety` |
| Theorem 1 (`thm:spec-implies-lc`, L339) | `spec_implies_leaderCompleteness`, `reachable_leaderCompleteness` |
| Theorem 2 (`thm:spec-implies-sms`, L345) | `spec_implies_stateMachineSafety`, `reachable_stateMachineSafety` |

## Formalization Notes

- **Companion TLA+ specifications**: The compiled preprint `arXiv:2109.11987` presents the state
  variables (Figure 2), the eight action signatures (Figure 3), the safety properties and temporal
  specification (Definitions 1–3), the 20 named conjuncts of `MRRInd` (Figure 4), the inductive
  invariance and safety statements (Lemmas 1–3, Theorems 1–2), and the Figure 5 proof excerpt of
  Lemma 3, while deferring the full TLA+ bodies of the eight actions (`MongoRaftReconfig.tla`) and
  inductive invariant conjuncts (`MongoRaftReconfigIndInv.tla`) to its supplementary materials. All
  eight actions and all 20 conjuncts are formalized explicitly in Lean 4 and verified end-to-end.
- **Static typing for `TypeOK`**: As noted in Section 4.3 of the paper, `TypeOK` (Figure 4,
  group `T`) is required in untyped TLA+ to constrain variable domains and codomains. In Lean 4,
  the structure `State` statically enforces all seven typing constraints of Figure 2, while
  `MRRInd` bundles the 19 semantic conjuncts of groups `E₁`, `L₁`, `L₂`, `C₁`, `C₂`, and `N`.
- **Committed entry representation and 1-based indexing**: Following Figure 5 and conjuncts
  `CommittedEntryIndexesAreNonZero` and `CommittedTermMatchesEntry`, logs use 1-based indexing
  via `InLog` and committed entries are represented as `CommittedEntry` records storing
  `(index, entryTerm, commitTerm)`. `StateMachineSafety` proves full record equality
  `c₁.index = c₂.index → c₁ = c₂` (Figure 5), and `stateMachineSafety_term_eq` projects the
  term-equality statement of Definition 2.
- **Finiteness assumptions**: Consistent with Section 2.1 ($Server = \{s_1, \dots, s_n\}$),
  `commits_are_log_entries` and `mrrInd_implies_stateMachineSafety` (Lemma 3) assume
  `[Finite Server] [Nonempty Server]` so that a server maximizing `(configTerm, configVersion)`
  exists and witnesses non-emptiness of `ActiveConfigSet`. In `spec_implies_stateMachineSafety`
  (Theorem 2), `[Nonempty Server]` is discharged automatically from `MRRInit` (via non-emptiness
  of the initial configuration), so only `[Finite Server]` is assumed. Lemma 1, Lemma 2, and
  Theorem 1 require only `[DecidableEq Server]` without a finiteness assumption on `Server`.
- **Action generality**: `CommitEntry` permits committing any in-bounds entry of the primary's
  current term replicated on a same-term quorum (generalizing tail-only commits), and
  `OplogCommitment` in `Reconfig` requires every committed entry to be replicated on a quorum of
  the primary's current configuration (matching Figure 3 and generalizing single-quorum checks).
- **Upstream `Cslib` reuse**: The protocol transition relation and infinite behaviors are built
  directly on `Cslib.LTS` (`TrInv`, `MTrInv`, `mtrInv_of_trInv`, `CanReach`) and
  `Cslib.ωSequence` (`Cslib.LTS.OmegaExecution`, `OmegaExecution.extract_mTr`).
