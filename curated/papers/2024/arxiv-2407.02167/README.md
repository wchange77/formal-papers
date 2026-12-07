# Reusable Formal Verification of DAG-based Consensus Protocols

Lean 4 (`v4.36.0`) formalization of Nathalie Bertrand, Pranav Ghorpade, Sasha Rubin, Bernhard
Scholz, and Pavle Subotić, *Reusable Formal Verification of DAG-based Consensus Protocols*
(`arXiv:2407.02167`).

All definitions, safety invariants, compositional refinement theorems, end-to-end Byzantine Atomic
Broadcast (BAB) safety theorems, and concrete non-vacuity/sharpness witnesses are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Reusable Formal Verification of DAG-based Consensus Protocols*
- **Author(s)**: Nathalie Bertrand, Pranav Ghorpade, Sasha Rubin, Bernhard Scholz, Pavle Subotic
- **Copyright**: Copyright © 2024 Nathalie Bertrand, Pranav Ghorpade, Sasha Rubin, Bernhard Scholz, Pavle Subotic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02167 (`arXiv:2407.02167`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the entire safety framework and all five DAG-based consensus protocols
analyzed in `arXiv:2407.02167` (Sections 2 and 3, Properties 1 and 2, Listings 1–7):

1. **General BAB Safety Reduction (§2)**: `LocalDAG`, recursive `Vertex`, Property 1
   (`ConsistentCausalHistory`), Property 2 (`AnchorAgreement`), deterministic incremental
   topological delivery (`deliverUpTo`), and the proof that Properties 1 and 2 together imply
   `BABIntegrity`, `BABTotalOrder`, and `BABCausalOrder`.
2. **Three Reusable DAG Construction Building Blocks (§3.1)**:
   - *Reliable Structured DAG* (`relStructLTS`): `DagConsistency`, `ReferenceConsistency`, and
     Property 1.
   - *Unreliable Structured DAG* (`unrelStructLTS`): support/ratification (`Supports`,
     `RatifiesIn`, `IsRatified`, `ratifiedVertex`), `RatificationConsistency`, and Property 1.
   - *Unreliable Unstructured DAG* (`unrelUnstructLTS`): `Sees`, `StronglySees`, witness frames
     (`witnessFrame`, `IsWitness`), `Witness` / `witnessDAG`, `StronglyseenConsistency`, and
     Property 1.
3. **Two Reusable Ordering Building Blocks (§3.2)**:
   - *Global Perfect Coin (GPC) Ordering* (`gpcLTS`): wave-DAG (`WaveNode`, `leaderChain`),
     `LeaderConsistency`, and composition of Vertex Agreement + Position Agreement into Property 2.
   - *Virtual Voting (VV) Ordering* (`vvLTS`): abstract node view (`VVNodeView`), recursive virtual
     voting and decision rules (`vvVote`, `vvDecides`), `FameConsistency`, and reduction to
     Property 2.
4. **Five Compositional Protocol Safety Proofs (§3.3)**: TLA+-style stuttering interface
   refinements (`StutteringRefinementOn`) combining the building blocks to prove `BABIntegrity`,
   `BABTotalOrder`, and `BABCausalOrder` for **DAG-Rider**, **Eventually Synchronous BullShark**,
   **Cordial Miners**, the **Aleph variant**, and **Hashgraph**, parameterized over arbitrary
   finite process sets `P` with `3 * f < Fintype.card P` and `F.card ≤ f`.
5. **Non-Vacuity & Sharpness Witnesses**: Concrete `Fin 4` (`n = 4, f = 1`) reachable executions
   for all five protocols achieving non-empty delivery (including explicit Byzantine equivocation
   in Cordial Miners and a genuine Byzantine fork in Hashgraph), together with sharpness
   counterexamples showing that `3 * f < n` fails at `(n = 3, f = 1)` and that `LocalDAG`
   inconsistency breaks causal-history agreement without downward closure.

Consistent with Section 2 of `arXiv:2407.02167` (`main.tex:152-154`), probabilistic liveness
properties (Agreement and Validity) and the empirical TLAPS proof-effort benchmarks in Section 4 /
Table 1 (`main.tex:496-530`) are outside the formal safety theorems.

## Upstream Library Reuse

| Upstream Module | Reused Declarations | Usage in `Papers.arxiv_2407_02167` |
| :--- | :--- | :--- |
| `Cslib.Foundations.Semantics.LTS.Basic` | `Cslib.LTS`, `MTr`, `TrInv`, `MTrInv`, `mtrInv_of_trInv`, `CanReach` | Transition systems, inductive invariants, and stuttering interface refinement |
| `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort` | `topologicalSort`, `IsTopologicalOrder`, `nodup_topologicalSort`, `mem_topologicalSort`, `isTopologicalOrder_topologicalSort_iff` | Deterministic topological linearization in `deterministicTopoSort` and `deliverUpTo` |
| `CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems` | `thresholdQuorums`, `isThresholdDisseminationQuorumSystem_thresholdQuorums_sub` | Honest-member quorum intersection (`quorum_inter_honest`, `quorum_inter_nonempty`) |
| `CslibFrontier.Computability.Distributed.PartialSynchrony.Basic` | `quorum_inter_notMem` | Strengthened quorum intersection (`quorum_inter_honest_two_f_add_one`) |

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2407_02167.lean` | Public root re-export of all nine submodules |
| `Papers/arxiv_2407_02167/Defs.lean` | Quorum intersection, `LocalDAG`, recursive `Vertex`, Property 1, Property 2, deterministic delivery, BAB safety reduction, `ReachableFrom`, `StutteringRefinementOn` |
| `Papers/arxiv_2407_02167/StructuredDAG.lean` | Reliable Structured DAG (`relStructLTS`, `DagConsistency`, `ReferenceConsistency`) and Unreliable Structured DAG (`unrelStructLTS`, ratification, `RatificationConsistency`) |
| `Papers/arxiv_2407_02167/UnstructuredDAG.lean` | Unreliable Unstructured DAG (`unrelUnstructLTS`), `Sees`, `StronglySees`, `witnessFrame`, `Witness`, `witnessDAG`, `StronglyseenConsistency` |
| `Papers/arxiv_2407_02167/GPCOrdering.lean` | GPC ordering (`GPCState`, `gpcLTS`, `leaderChain`, `LeaderConsistency`, `gpcAnchor`, Property 2 reduction) |
| `Papers/arxiv_2407_02167/VVOrdering.lean` | Virtual Voting (`VVNodeView`, `vvVote`, `vvDecides`, `VVState`, `vvLTS`, `FameConsistency`, `vvAnchor`, Property 2 reduction) |
| `Papers/arxiv_2407_02167/GPCProtocols.lean` | Compositional refinements and BAB safety for DAG-Rider, ES BullShark, and Cordial Miners |
| `Papers/arxiv_2407_02167/VVProtocols.lean` | Compositional refinements and BAB safety for the Aleph variant and Hashgraph |
| `Papers/arxiv_2407_02167/Witnesses.lean` | Sharpness counterexamples and non-vacuity traces for DAG-Rider, ES BullShark, Cordial Miners (with equivocation), and Aleph |
| `Papers/arxiv_2407_02167/HashgraphWitness.lean` | Full multi-frame Hashgraph witness trace with non-empty delivery and a genuine Byzantine fork |

## Paper-to-Lean Correspondence (`main.tex`)

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2407_02167` |
| :--- | :--- |
| §2 BFT threshold $f < n/3$ (`main.tex:125,534`) | `quorum_inter_honest`, `quorum_inter_honest_two_f_add_one`, `not_quorum_inter_honest_three_one` |
| §2 BAB Integrity & Total Order (`main.tex:136-138`) | `BABIntegrity`, `BABTotalOrder`, `BABCausalOrder` |
| §2.1 Recursive vertex & local DAG (`main.tex:159-163`, Listing 1 `main.tex:299-307`) | `LocalDAG`, `Vertex`, `Vertex.causalHistory`, `Vertex.DownwardClosed`, `Vertex.toLocalDAG` |
| Property 1: Consistent Causal History (`main.tex:165-167,291-294`) | `ConsistentCausalHistory`, `Vertex.consistentCausalHistory_of_downwardClosed` |
| Property 2: Anchor Agreement (`main.tex:196-198`) | `AnchorAgreement`, `anchorAgreement_of_vertexAgreement_and_leaderConsistency`, `anchorAgreement_of_fameConsistency` |
| §2.2 Incremental deterministic delivery & BAB safety (`main.tex:202-208`) | `deterministicTopoSort`, `deliverUpTo`, `bab_safety_of_consistentCausalHistory_and_anchorAgreement`, `bab_safety_vertex_of_anchorAgreement` |
| §3.1 Reliable Structured DAG & Listing 1 (`main.tex:295-317`) | `RelStructState`, `relStructLTS`, `RelStructInv` |
| Listing 3 `DagConsistency` (`main.tex:356-360`) | `DagConsistency`, `relStruct_dagConsistency`, `relStruct_consistentCausalHistory` |
| Listing 6 `ReferenceConsistency` (`main.tex:435-441`) | `ReferenceConsistency`, `referenceConsistency_of_dagConsistency_and_closed`, `relStruct_referenceConsistency` |
| §3.1 Unreliable Structured DAG & Listing 2 `Receive` (`main.tex:318-336`) | `UnrelStructState`, `unrelStructLTS`, `Supports`, `RatifiesIn`, `IsRatified`, `ratifiedVertex`, `UnrelStructInv` |
| Listing 3 `RatificationConsistency` (`main.tex:365-370`) | `RatificationConsistency`, `unrelStruct_isRatified_unique`, `unrelStruct_ratificationConsistency`, `unrelStruct_consistentCausalHistory` |
| §3.1–3.2 Unreliable Unstructured DAG & Listing 5 `WitnessSet`/`witnessDAG` (`main.tex:184-186,417-427`) | `UnrelUnstructState`, `unrelUnstructLTS`, `Sees`, `StronglySees`, `witnessFrame`, `IsWitness`, `Witness`, `witnessDAG`, `UnrelUnstructInv` |
| Listing 6 `StronglyseenConsistency` (`main.tex:446-452`) | `StronglyseenConsistency`, `unrelUnstruct_stronglyseenConsistency`, `unrelUnstruct_consistentCausalHistory` |
| §3.2 GPC Ordering, Listing 4 `leaderRelation`/`chooseLeader` & Listing 3 `LeaderConsistency` (`main.tex:343-409`) | `WaveNode`, `GPCState`, `leaderChain`, `gpcLTS`, `LeaderConsistency`, `gpc_leaderConsistency`, `gpcAnchor` |
| §3.2 Virtual Voting Ordering & Listing 6 `FameConsistency` (`main.tex:412-461`) | `VVNodeView`, `VVRefConsistent`, `vvVote`, `vvDecides`, `vv_decision_agreement`, `VVState`, `vvLTS`, `FameConsistency`, `vv_fameConsistency`, `vvAnchor` |
| §3.3 TLA+ Interface Refinement & Listing 7 (`main.tex:465-493`) | `ReachableFrom`, `StutteringRefinementOn`, `StutteringRefinementOn.maps_reachable`, `StutteringRefinementOn.preserves_invariant`, `StutteringRefinementOn.comp` |
| Protocol 1: DAG-Rider (`main.tex:216,271,474-493`) | `relStructGPCLTS`, `relStructGPC_refines_relStruct`, `relStructGPC_refines_gpc`, `dagRiderLTS`, `dagRider_bab_safety`, `dagRider_nonvacuous` |
| Protocol 2: Eventually Synchronous BullShark (`main.tex:128,216-217,271`) | `roundRobinLeader`, `esBullSharkLTS`, `esBullShark_bab_safety`, `esBullShark_nonvacuous` |
| Protocol 3: Cordial Miners (`main.tex:216,384`) | `cmWaveEdges`, `CMDirectCommit`, `cordialMiners_commit_implies_future_ratifies`, `cordialMinersLTS`, `cordialMiners_refines_unrelStruct`, `cordialMiners_refines_gpc`, `cordialMiners_bab_safety`, `cordialMiners_nonvacuous_with_equivocation` |
| Protocol 4: Aleph Variant (`main.tex:111,226-230,263`) | `alephView`, `alephLTS`, `aleph_refines_relStruct`, `aleph_refines_vv`, `aleph_bab_safety`, `aleph_nonvacuous` |
| Protocol 5: Hashgraph (`main.tex:184-186,226-230,417-428`) | `hashgraphView`, `hashgraphLTS`, `hashgraph_refines_unrelUnstruct`, `hashgraph_refines_vv`, `hashgraphAnchor`, `hashgraph_bab_safety`, `hashgraph_nonvacuous_with_fork` |

## Modeling Conventions

- **Correct-process quantifier on `FameConsistency`**: In Listing 6 (`main.tex:457-460`), the
  abbreviated TLA+ snippet for `FameConsistency` omits the guard `p ∉ faulty ∧ q ∉ faulty`, whereas
  Property 2 (`main.tex:196-198`), Section 2 (`main.tex:125-127`), and all other five safety
  invariants in Listings 3 and 6 quantify over correct processes `p, q ∉ faulty`. Because Byzantine
  processes may deviate arbitrarily from the protocol, `FameConsistency` quantifies over correct
  processes `p, q ∉ s.faulty` in alignment with Property 2.
- **Round and wave indexing**: Structured DAG rounds in `StructuredDAG` start at `1` (`1 ≤ r`),
  matching the `r ≠ 0` guards in `DagConsistency` and `RatificationConsistency` (Listing 3,
  `main.tex:358,367`), with round-1 vertices having empty reference lists. Unstructured DAG witness
  frames start at `0` (`witnessFrame`), matching Section 2.2 (`main.tex:194`).
- **Deterministic tie-breaking**: `Vertex.linearOrder` provides a canonical linear order on
  recursive vertices via an injective preorder encoding `Vertex.encode`, enabling fully
  deterministic topological sorting (`deterministicTopoSort`) over arbitrary linearly ordered
  process and block types without additional axioms.
