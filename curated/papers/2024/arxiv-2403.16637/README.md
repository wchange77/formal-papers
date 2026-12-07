# Formally Verifying the Safety of Pipelined Moonshot Consensus Protocol

Lean 4 (`v4.36.0`) formalization of the Pipelined Moonshot Byzantine Fault Tolerant (BFT)
State Machine Replication (SMR) consensus protocol and its inductive safety proof from
M. Praveen, Raghavendra Ramesh, and Isaac Doidge, *Formally Verifying the Safety of Pipelined
Moonshot Consensus Protocol* (`arXiv:2403.16637`, FMBC 2024).

## Source & Attribution

- **Title**: *Formally Verifying the Safety of Pipelined Moonshot Consensus Protocol*
- **Author(s)**: M. Praveen, Raghavendra Ramesh, Isaac Doidge
- **Copyright**: `\Copyright{Supra. This work, as part of the collaborative efforts of M.~Praveen, Raghavendra Ramesh and Isaac Doidge, falls under the intellectual property rights asigned to Supra in accordance with their agreements}`
- **Source**: https://arxiv.org/abs/2403.16637 (`arXiv:2403.16637`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

Pipelined Moonshot is a rotating-leader chain-based BFT SMR protocol that pipelines normal,
optimistic, and fallback proposal/voting paths across numbered views. Following the abstract
quorum model and five-stage inductive proof architecture of `arXiv:2403.16637` (Sections 3, 4,
5, and Appendix A), this formalization:

- Reuses `Cslib.Distributed.ByzantineQuorum.QuorumSystem`,
  `Cslib.Distributed.ByzantineQuorum.QuorumSystem.IsThresholdDisseminationQuorumSystem`,
  `Cslib.Distributed.ByzantineQuorum.thresholdQuorums`, and
  `Cslib.Distributed.ByzantineQuorum.isThresholdDisseminationQuorumSystem_thresholdQuorums_sub`
  from `CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems` to connect the
  abstract quorum intersection property (Section 4.1) to any finite network with fewer than
  one-third Byzantine validators (`3 * f < Fintype.card P`, `F.card ≤ f`), including the paper's
  `n = 3 * f + 1` convention with quorum size `2 * f + 1`.
- Models the full asynchronous Pipelined Moonshot transition system without ghost proof state:
  normal, optimistic, and fallback proposals and typed votes (`VoteKind`), quorum certificates
  (`QuorumCert`), timeout messages (`TimeoutMsg`) and timeout certificates (`TimeoutCert`) with
  highest-QC selection (`HighestQC`), view-timer expiry (`timerExpire`), `(f + 1)` timeout
  synchronization (`timeoutSync`), `qcProcessing`, `tcProcessing`, optimistic proposal emission
  upon voting, direct and indirect commit (`directCommit`), and arbitrary authenticated Byzantine
  behavior (`byzSend`).
- Proves every stage of the Section 4.3 safety proof DAG under standard Lean axioms, together
  with deterministic SMR state agreement, first-order definability of the parent relation from its
  transitive closure (Section 5), a concrete 25-step multi-path execution witness on `Fin 4`
  (`n = 4, f = 1`), and a concrete 14-step threshold-sharpness fork counterexample on `Fin 3`
  (`n = 3, f = 1`).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_16637/Blockchain.lean` | Inductive block tree `Block`, `DirectlyExtends`, `IsAncestor`, `IsProperAncestor`, `Block.chain`, `Block.ancestors`, prefix equivalence, common-descendant comparability, and transitive-closure cover characterization (Section 5). |
| `Papers/arxiv_2403_16637/Protocol.lean` | `HasQuorumIntersection` with `CslibFrontier` threshold bridges, `VoteKind`, `QuorumCert`, `TimeoutMsg`, `TimeoutCert`, `HighestQC`, `MoonshotMsg`, `ValidatorState`, `MoonshotState`, `sendPrepareNCondition`, `MoonshotAction`, `moonshotStep`, `MoonshotReachable`, `localBlockchain`, `BlockchainPrefix`, and `executeBlockchain`. |
| `Papers/arxiv_2403_16637/Invariants.lean` | Unconditional base inductive invariants `BaseInvariant` preserved across all protocol actions (`MoonshotReachable.baseInvariant`). |
| `Papers/arxiv_2403_16637/Safety.lean` | Quorum invariants (`optQC_not_with_tc`, `qc_unique_per_view`, `certified_parent_certified_and_earlier`, `normalProposal_parent_view_lt`), five-stage proof DAG (`quorum_after_ldc`, `quorum_after_ldc_descendant`, `all_ancestors_committed`, `committed_blocks_ancestors`, `latest_committed_ancestors`, `full_safety`), `pipelinedMoonshot_safety`, `pipelinedMoonshot_smr_agreement`, and Byzantine-threshold safety theorems. |
| `Papers/arxiv_2403_16637/Witnesses.lean` | Concrete `Fin 4` multi-path non-vacuity witness (`exists_multipath_execution_fin4`) and `Fin 3` threshold-sharpness fork counterexample (`exists_moonshot_fork_fin3`). |
| `Papers/arxiv_2403_16637.lean` | Top-level package export importing all five modules. |

## Paper Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2403_16637`) |
| :--- | :--- |
| Section 3, Figure 1 & Appendix A Table 2 | `MoonshotAction`, `moonshotStep`, `MoonshotReachable`, `sendPrepareNCondition` |
| Section 4.1 (Quorum intersection) & Section 3 (`f < n/3`, `n = 3f + 1`) | `HasQuorumIntersection`, `hasQuorumIntersection_thresholdQuorums_sub`, `hasQuorumIntersection_three_f_plus_one` |
| Section 4.2 (`blockchain_prefix`, lines 303–309) | `BlockchainPrefix`, `localBlockchain` |
| Section 4.3 (`quorum_after_ldc`, line 382) | `quorum_after_ldc` |
| Section 4.3 item 1 (`quorum_after_ldc_descendant`, line 349) | `quorum_after_ldc_descendant` |
| Section 4.3 item 2 (`all_ancestors_committed`, line 350) | `all_ancestors_committed` |
| Section 4.3 item 3 (`committed_blocks_ancestors`, line 351) | `committed_blocks_ancestors` |
| Section 4.3 item 4 (`latest_committed_ancestors`, line 352) | `latest_committed_ancestors` |
| Section 4.2 (`full_safety`, lines 314–315) & Section 4.3 item 5 | `full_safety` |
| Section 3 *Safety* (lines 253–257) & Abstract (line 107) | `pipelinedMoonshot_safety`, `pipelinedMoonshot_smr_agreement`, `pipelinedMoonshot_safety_byzantine_threshold`, `pipelinedMoonshot_safety_three_f_plus_one` |
| Section 5 *Transitive closure* (`certified_block_ancestor_m5`, line 394) | `directlyExtends_iff_cover` |
| Appendix A (`ensure Rp < r_c`, lines 495–496) | `normalProposal_parent_view_lt`, `certified_parent_certified_and_earlier` |

## Modeling Notes

- **Block tree and hash collision resistance:** Following Sections 3 and 4.1, collision-resistant
  parent hash pointers are modeled directly by the inductive tree `Block Payload` (where each
  non-genesis block carries its proposal `view`, immediate `parent`, and opaque `payload`), while
  strict view monotonicity along certified chains (`bp.view < b.view`) is proved from the
  protocol rules rather than baked into the `Block` type.
- **Certificate validity and view-strict locks in timeouts:** Honest validators always satisfy
  `lock.view < view` and only send timeout messages for views `v' ≥ view`, so every honest
  timeout message embeds a valid QC from a strictly earlier view (`tm.lock.view < tm.view`).
  `TimeoutMsg.ValidIn` enforces this syntactic check when verifying timeout messages and timeout
  certificates, matching the protocol specification.
- **Concrete witnesses:** `exists_multipath_execution_fin4` verifies joint satisfiability of all
  hypotheses of `pipelinedMoonshot_safety_three_f_plus_one` across normal, optimistic, timeout,
  fallback, and direct/indirect commit transitions; `exists_moonshot_fork_fin3` verifies that
  weakening `3 * f < |P|` to `3 * f = |P|` admits a reachable safety-violating fork.
