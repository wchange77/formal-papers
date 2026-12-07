# SoK: Authenticated Prefix Relations (Lean 4 Formalization)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Aljoscha Meyer, *"SoK: Authenticated Prefix Relations -- A Unified Perspective On Relative Time-Stamping and Append-Only Logs"* (`arXiv:2308.13836`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Source & Attribution

- **Title**: *SoK: Authenticated Prefix Relations -- A Unified Perspective On Relative Time-Stamping and Append-Only Logs*
- **Author(s)**: Aljoscha Meyer
- **Copyright**: Copyright © 2023 Aljoscha Meyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.13836 (`arXiv:2308.13836`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **Mathlib**: `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `Finset`, `Nat.log`, `Nat.clog`, `Relation.ReflTransGen`, well-founded recursion, and arithmetic libraries.
- **TauCeti**: `Digraph.induce` and `Digraph.induce_adj` (`TauCeti.Combinatorics.Digraph.Basic`) for induced subgraph reachability in path unions and subgraph proofs.
- **Cslib**: `Relation.Acyclic`, `Relation.Terminating`, and `Relation.Normal` (`Cslib.Foundations.Relation.Defs`) for DAG termination and sink predicates.
- **CslibFrontier**: `Cslib.Crypto.CollisionResistant`, `Cslib.Crypto.isCollision`, `Cslib.Crypto.collisionGame`, `Cslib.Crypto.CollisionFinder`, `Cslib.Crypto.Game.succProbability`, `Cslib.Crypto.Negligible`, `Cslib.ProbComp.eval`, and `Cslib.Probability.PMF.{bind_apply_mono_on_support, map_true_mono}` (`CslibFrontier.Crypto.Computational.CollisionResistant`) for the game-based computational security reduction of Transitive Prefix Authentication Schemes.

## Module Architecture

Exported via `Papers/arxiv_2308_13836.lean` under `namespace Papers.arxiv_2308_13836`:

| Module | Scope (`main.tex`) |
| :--- | :--- |
| `Defs.lean` | Preliminaries (§3), Merkle DAGs, Definitions 1–7 (§4–§5.2), pools (§5.3), secure timestamping (§5.4) |
| `CoreTheorems.lean` | Propositions 1–4, Corollary 1 (§5.1–§5.2), computational collision-resistance reduction, timestamping (§5.4), §4–§5 witnesses |
| `LinearAndSkipSchemes.lean` | Linear & Full linking schemes (§6.1), CHAINIAC power-of-two skip list (§6.2), concrete PAS joint witness |
| `LaminarSchemes.lean` | Buldas–Laud laminar binary linking framework and unified `d`-ary antimonotone construction (§6.3) |
| `AntimonotoneBounds.lean` | Algebraic predecessor-cost calculus and unified `(2d + 1)t - (d + 1)` certificate-pool upper bound and sharpness (§6.3) |
| `AntimonotoneSchemes.lean` | Simple (`G_ls2`, `d = 2`) & Optimal (`G_ls3`, `d = 3`) antimonotone schemes and crossover analysis (§6.3) |
| `MerkleTree.lean` | Infinite Merkle tree `G_tree`, root characterization, tight commitment, `< 3n` vertex count, `2 ⌈log₂ n⌉` certificate pool (§6.4) |
| `ThreadedAuthTree.lean` | Threaded Authentication Tree `G_tat`: literal cycle witness, repaired DAG, `2 ⌈log₂ n⌉` certificates, `Ω(n log n)` edges (§6.5) |
| `Hypercore.lean` | Hypercore `G_hyper`: shared `merkleCertPath`, `TPAG`, `2 ⌈log₂ n⌉` certificates, `treeRoots` digest pool, `Ω(n log n)` edges (§6.6) |
| `CertificateTransparency.lean` | Certificate Transparency `G_ct`: `TPAG`, constant out-degree `≤ 2`, exact contraction onto `G_hyper`, `Ω(n log n)` merge vertices (§6.7) |

## Formalized Results Inventory

All declarations live in `namespace Papers.arxiv_2308_13836`:

### Core Framework (§3–§5)

- **Definition 1 (Prefix Authentication Scheme, `main.tex:425`)**: `PrefixAuthScheme`, `IterativeDigest`, instantiated concretely on `linearGraph` via `linear_pas_joint_witness`.
- **Merkle DAGs & Label Determination (§5, `main.tex:443–460`)**: `FiniteOutDAG`, `MerkleDAG`, `IsSink`, `outNbhd`, `reach`, `LabelDetermines`, `LabelDeterminesSet`, `FirstHit`, `IrredundantCut`, `IsCommitment`, `IsTightCommitment`, `IsPathUnionFrom`, `IsSinglePathFrom`.
- **Proposition 1 (Unique label determination, `main.tex:461`)**: `uniquely_determined_of_firstHit`, `uniquely_determined`, and counterexample `uniquely_determined_counterexample` (see Formalization Notes).
- **Definition 2 (Subgraph Proof, `main.tex:475`)**: `SubgraphProof`, `SubgraphProof.IsVerified`, and witness `subgraph_proof_sink_counterexample`.
- **Proposition 2 & Corollary 1 (`main.tex:483, 491`)**: `subgraph_proof`, `subgraph_proof_agree_of_no_collision`, `cor_subgraph_proof`.
- **Definitions 3–5 (Sequence Graph, Linking Scheme Graph, Linking Scheme, `main.tex:508–548`)**: `sequenceGraph`, `LinkingSchemeGraph`, `LinkingSchemeGraph.toTPAG`, `linkingDigest`, `linkingCertify`, `linkingVerify`, `linkingVerifyLiteral`.
- **Definitions 6–7 (TPAG & TPAS, `main.tex:568–589`)**: `TPAG`, `tpasDigest`, `tpasCertify`, `tpasVerify`.
- **Propositions 3 & 4 (TPAS & Linking Schemes are Prefix Authentication Schemes, `main.tex:553, 590`)**:
  - Completeness: `tpas_complete`.
  - Unforgeability (no-collision): `tpas_sound_committed_target`, `tpas_sound_committed_pair`, `maintheoremTransitive`, `maintheoremLinking`.
  - Game-based computational reduction: computable `extractTPASCollision`, `isCollision_extractTPASCollision`, `tpasCollisionFinder`, `succProbability_tpasForgeryGame_le_collisionGame`, and `tpasForgery_negligible_of_collisionResistant`.
- **Efficiency Criteria & Secure Timestamping (§5.3–§5.4, `main.tex:606–636`)**: `IsDigestPool`, `IsCertificatePool`, `IdentifierSpec`, `makeIdentifier`, `verifyIdentifier`, `verifyTimestamp`, `verifyIdentifier_complete`, `verifyIdentifier_sound`, `verifyTimestamp_complete`, `verifyTimestamp_sound`.

### Concrete Schemes (§6 & Table 1)

- **§6.1 Linear & Full Schemes (`main.tex:651–673`)**: `linearGraph` (`linear_cert_card`, `linear_certPool_card`, `linear_certPool_valid`, `linear_digestPool_valid`, `linear_edges_card`, `linear_pas_joint_witness`); `fullGraph` (`full_outDegree`, `full_edges_card`, `full_digestPool_valid`).
- **§6.2 Skip List Schemes (`main.tex:674–688`)**: CHAINIAC power-of-two `skipGraph` (`skip_cert_pow_two_card` giving exact `k(k + 1) / 2 + 1` at `(1, 2^k)`, `skip_outDegree_le`, `skip_edges_le` `≤ 3n`), plus `skip_all_divisors_superlinear` for unrestricted divisors.
- **§6.3 Antimonotone Binary Schemes (`main.tex:689–765`)**:
  - General laminar framework: `IsLaminarJump`, `mkLaminarGraph`, `laminar_outDegree_le_three`, `laminar_edges_le`, and unified `d`-ary `antimonoJump`, `antimonoJump_isLaminar`, `antimono_certPool_valid`, `antimono_digestPool_valid`, `antimono_certPool_card_le`, `antimono_certPool_card_sharp`.
  - Simple antimonotone `G_ls2` (`d = 2`): `gFun`, `f2`, `ls2Graph`, `ls2CertPool`, `ls2DigestPool`, `ls2_certPool_valid`, `ls2_digestPool_valid`, `ls2_outDegree_le_three`, `ls2_edges_le`, `ls2_certPool_card_le` (`≤ 5 ⌊log₂ n⌋ - 3` for `n ≥ 4`), `ls2_certPool_card_pow_two` (`= 5t - 3` at `2^t`).
  - Optimal antimonotone `G_ls3` (`d = 3`): `hFun`, `f3`, `ls3Graph`, `ls3CertPool`, `ls3DigestPool`, `ls3_certPool_valid`, `ls3_digestPool_valid`, `ls3_outDegree_le_three`, `ls3_edges_le`, `ls3_certPool_card_le` (`≤ 7 ⌊log₃(2n)⌋ - 4` for `n ≥ 5`), `ls3_certPool_card_sharp` (`= 7t - 4` at `(3^t - 1)/2 + 1`), `ls3_p24_redundant`.
  - Sharp crossover between `G_ls2` and `G_ls3`: `antimonotone_crossover_4096` (`∀ n ≥ 4096`) paired with counterexample `antimonotone_crossover_128_counterexample` (`n = 365, 4095`).
- **§6.4 Merkle Trees (`main.tex:766–789`)**: `merkleTreeDAG`, `treeRoots`, `mem_treeRoots_iff`, `treeRoots_tightCommitment`, `treeRoots_labelDetermines_succ`, `treeRoots_card_eq`, `treeRoots_card_le`, `treePrefix_card_eq`, `treePrefix_card_lt_three_mul` (`< 3n`), `treePrefix_step_pow_two`, `treeCertPool`, `treeCertPool_outNbhd_card` (`= 2 ⌈log₂ n⌉` for `n ≥ 2`).
- **§6.5 Threaded Authentication Trees (`main.tex:790–808`)**: `tatGraph`, `tat_digestVertex_tight`, `tat_outNbhd_treeCertPool`, `tat_certPool_card` (`= 2 ⌈log₂ n⌉`), `tat_certPool_valid`, `tat_digestPool_valid`, `tat_edges_top_half`, `tat_edges_superlinear` (`Ω(n log n)`), `tatLiteral_has_cycle`, and `tat_identifier_pow_two`.
- **§6.6 Hypercore (`main.tex:809–837`)**: `hypercoreGraph`, `merkleCertPath_props`, `hypercore_certPool_card` (`= 2 ⌈log₂ n⌉`), `hypercore_certPool_valid`, `hypercore_digestPool_valid`, `hypercore_edges_superlinear` (`Ω(n log n)`).
- **§6.7 Certificate Transparency (`main.tex:838–858`)**: `ctGraph`, `ct_outDegree_le_two`, `ct_contraction_to_hypercore`, `ct_certPool_card` (`= 2 ⌈log₂ n⌉`), `ct_certPool_valid`, `ct_digestPool_valid`, `ct_vertices_superlinear` (`Ω(n log n)`).

## Formalization Notes

Every discrepancy noted below was encountered when translating the compiled source (`arXiv:2308.13836`, `main.tex`) into Lean 4 and is accompanied by a compiling counterexample theorem and a sharp repair under standard Lean axioms:

1. **Proposition 1 — redundant vertices in `U` (`main.tex:461–463`)**: The source states that if `U` label-determines `v` and `M, M'` agree on `v`, then `M` and `M'` must agree on every `u ∈ U` (assuming no hash collisions). If `U` contains an unreachable vertex or a vertex shadowed behind another vertex of `U` on every maximal path from `v`, `M` and `M'` can disagree at `u` without creating a hash collision; witnessed by `uniquely_determined_counterexample`. The sharp statement holds for every vertex `u ∈ U` that is a first hit of `U` on some maximal path from `v` (`FirstHit`), proved in `uniquely_determined_of_firstHit`, and in particular for every `u ∈ U` whenever `U` is an irredundant cut (`IrredundantCut`, proved in `uniquely_determined` and satisfied automatically by `N⁺(P)` via `outNbhd_irredundantCut`).
2. **Definition 2 — subgraph proofs and sink vertices (`main.tex:475–481`)**: A subgraph proof over `P` cannot admit a sink inside `P`, because sink labels are external data rather than hashes of outgoing neighbors (`subgraph_proof_sink_counterexample`). `SubgraphProof` records the standard non-sink condition `∀ w ∈ P, ¬ IsSink M.dag.graph w` and verifies `v ∈ P` (needed for `evalLabel` to bind `v` to `P`), under which Proposition 2 (`subgraph_proof`) and Corollary 1 (`cor_subgraph_proof`) hold.
3. **Definition 1 & Definition 5 — `d_s` check and committed targets (`main.tex:431, 543`)**:
   - In Definition 5 (`main.tex:543`), the literal verification formula omits comparing the supplied source digest `d_s` against the proof-evaluated label at `p_{len_s}`, allowing an arbitrary fake `d_s` to verify (`linkingVerifyLiteral_forgeable`). Adding the `d_s` check (`linkingVerify` / `tpasVerify`) matches Definition 7 (`main.tex:587`) and restores soundness.
   - In Definition 1 (`main.tex:431`), if `d_t` is not required to be the authentic digest of a target sequence `t`, an adversary can pick `s` of length `len_s = 0` or construct a valid certificate for an uncommitted `d_t` without finding a hash collision (`uncommitted_target_forgery`). Both the no-collision soundness theorems (`tpas_sound_committed_target`, `tpas_sound_committed_pair`) and the computational reduction (`tpasForgery_negligible_of_collisionResistant`) state the standard committed-target unforgeability condition (as used in the paper's proof of Proposition 4 and Section 5.4 timestamping).
4. **Section 6.2 — Skip List divisor condition (`main.tex:676`)**: The text writes an extra edge `(n, n - k)` for every divisor `k ∣ n` (`k < n`), which yields `Ω(n log n)` edges (`skip_all_divisors_superlinear`, proved by summing `d(m) - 1`). Restricting `k` to powers of two (`k = 2^j ∣ n`, `2^j < n`), matching the paper's CHAINIAC Figure and `O(n)` edge analysis (`main.tex:681–685`), gives at most `3n` edges (`skip_edges_le`) and exact certificate size `k(k + 1)/2 + 1` at `(1, 2^k)` (`skip_cert_pow_two_card`).
5. **Section 6.3 — Antimonotone schemes (`main.tex:694–706, 741–749, 760`)**:
   - The literal formulas for `f₂` (`main.tex:702`) and `f₃` (`main.tex:747`) include a trailing `- 1` that evaluates to `0 ∉ ℕ_{≥ 1}` on `n = 2, 3` (`f2Literal_out_of_range`) and `n = 2, 4` (`f3Literal_out_of_range`). Omitting the spurious `- 1` yields the canonical 1-indexed Buldas–Laud jumps `f2` and `f3`, which satisfy the laminar non-crossing property (`f2_isLaminar`, `f3_isLaminar`) even though `f2` is not globally antitone (`f2_not_globally_antitone`).
   - At generation 1 (`n = 2` in `G_ls2`), `|N⁺(ls2CertPool 2)| = 3 > 2 = 5 ⌊log₂ 2⌋ - 3` (`ls2_certPool_card_two`); the claimed bounds `5 ⌊log₂ n⌋ - 3` and `7 ⌊log₃(2n)⌋ - 4` hold sharply from generation 2 onward (`n ≥ 4` for `G_ls2`, `n ≥ 5` for `G_ls3`; `ls2_certPool_card_le`, `ls3_certPool_card_le`, `ls2_certPool_card_pow_two`, `ls3_certPool_card_sharp`).
   - Comparing `7 ⌊log₃(2n)⌋ - 4 < 5 ⌊log₂ n⌋ - 3` (`main.tex:760`), the text states the inequality holds for all `n ≥ 128`, whereas it fails at `n = 365` (`38 > 37`) and `n = 4095` (`52 = 52`), witnessed by `antimonotone_crossover_128_counterexample`. The sharp threshold is `n ≥ 4096`, proved in `antimonotone_crossover_4096`.
   - In `main.tex:754`, the caption for `G_ls3` at `n = 19` includes `p_24`; `ls3_p24_redundant` shows that `p_24` is not needed to cover `cert(19, t)` or `cert(s, 19)`.
6. **Sections 6.4–6.7 & Table 1 — Merkle trees, TAT, Hypercore, and CT (`main.tex:771, 792, 807, 822, 836, 849, 886–894`)**:
   - In `main.tex:771`, `V_tree` omits the sink set `ℕ_{≥ 1}` referenced by edges `((n, 0), n)`; `TreeVertex` includes `.sink n` explicitly.
   - In `main.tex:807` and Table 1 (`main.tex:894`), the digest pool `treeRoots n` has size `|(natBits n)| ≤ ⌊log₂ n⌋ + 1` (`treeRoots_card_le`), which reaches `⌊log₂ n⌋ + 1` at `n = 2^k - 1` (`natBits_two_pow_sub_one`), off by 1 from `⌊log₂ n⌋`.
   - In `main.tex:792`, connecting `(n, 0)` to `roots([G_tree]_n)` rather than `roots([G_tree]_{n - 1})` creates a self-loop at `(1, 0)` and a 2-cycle `(2, 0) ↔ (2, 1)` (`tatLiteral_has_cycle`). Connecting `(n, 0)` to `treeRoots (n - 1)` restores acyclicity (`tatDAG`) and matches the paper's figure and `2 ⌈log₂ n⌉` certificate analysis (`tat_certPool_card`).
   - In `main.tex:836` and Table 1 (`main.tex:893`), the worst-case identifier size of `G_tat` is listed as `O(1)`, whereas `|N⁺({(2^k, 0)})| = k + 1` grows as `Θ(log n)` (`tat_identifier_pow_two`).
   - Minor typographic slips in `main.tex:822, 849` (`dock(len_t)` where `dock(len_s)` is intended in the certificate stopping condition) are formalized with the intended `len_s` endpoint (`merkleCertPath`).
