# Formally Verified Asymptotic Consensus in Robust Networks

Lean 4 formalization of the Weighted-Mean Subsequence Reduced (W-MSR) resilient asymptotic
consensus theory in time-invariant directed networks under the $F$-total malicious threat model.

## Source & Attribution

- **Title**: *Formally verified asymptotic consensus in robust networks*
- **Author(s)**: Mohit Tekriwal, Avi Tachna-Fram, Jean-Baptiste Jeannin, Manos Kapritsos, Dimitra Panagou
- **Copyright**: Copyright © 2022 Mohit Tekriwal, Avi Tachna-Fram, Jean-Baptiste Jeannin, Manos Kapritsos, Dimitra Panagou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13833 (`arXiv:2202.13833v1`); arXiv cs.PL (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, counterexample constructions, and main theorems from the
compiled source (`samplepaper.tex`, Sections 2–3 and Appendices A–D)
are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 Problem formulation | `Papers/arxiv_2202_13833/NetworkDefs.lean` | `inNeighbors`, `inclusiveNeighbors`, `normalNodes` |
| §2.2 Threat model (Definitions 2–3) | `Papers/arxiv_2202_13833/NetworkDefs.lean` | `IsFTotal`, `IsFTotallyBounded` |
| §2.3 $(r, s)$-robustness (Definition 4, Fig. 1(a)) | `Papers/arxiv_2202_13833/NetworkDefs.lean` | `boundarySet`, `IsRSRobust`, `completeFourDigraph_isRSRobust` |
| §2.2 & §3.1 Malicious behavior (Definition 1) | `Papers/arxiv_2202_13833/WmsrDynamics.lean` | `IsMaliciousAt`, `IsMalicious`, `FTotalMalicious` |
| §2.4 & §3.1 W-MSR sorting & extreme removal | `Papers/arxiv_2202_13833/WmsrDynamics.lean` | `sortedIncl`, `removedBelow`, `removedAbove`, `retainedNeighbors`, `partition_inclusiveNeighbors` |
| §3.1 & Appendix A Safety condition (Lemma 1) | `Papers/arxiv_2202_13833/WmsrDynamics.lean` | `exists_lower_normal_bound`, `exists_upper_normal_bound`, `safety_condition` |
| §3.2 Consensus spec & interval bound | `Papers/arxiv_2202_13833/WmsrDynamics.lean` | `normalMin`, `normalMax`, `ResilientAsymptoticConsensus`, `interval_bound` |
| §3.2 & Appendices B–C Sufficiency (Lemma 2) | `Papers/arxiv_2202_13833/Sufficiency.lean` | `normalMin_tendsto`, `normalMax_tendsto`, `epsSeq`, `highSet`, `lowSet`, `exists_in_intersection`, `high_node_step_bound`, `low_node_step_bound`, `sufficiency` |
| §3.3 & Appendix D Necessity (Lemma 3) | `Papers/arxiv_2202_13833/Necessity.lean` | `necessity` |
| §3.4 Main consensus theorem (Theorem 1) | `Papers/arxiv_2202_13833/Necessity.lean` | `wmsr_theorem`, `completeFourDigraph_wmsr_consensus` |
