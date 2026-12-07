# BuffCut: Prioritized Buffered Streaming Graph Partitioning (`arXiv:2602.21248`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, buffer scoring functions,
algorithms, data-structure invariants, and complexity bounds from *BuffCut: Prioritized Buffered
Streaming Graph Partitioning* (`arXiv:2602.21248`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *BuffCut: Prioritized Buffered Streaming Graph Partitioning*
- **Author(s)**: Linus Baumgärtner, Adil Chhabra, Marcelo Fonseca Faraj, Christian Schulz
- **Copyright**: Copyright © 2026 Linus Baumgärtner, Adil Chhabra, Marcelo Fonseca Faraj, and
  Christian Schulz
- **Source**: https://arxiv.org/abs/2602.21248 (`arXiv:2602.21248`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, equations, algorithms, invariants, and
algorithmic complexity claims in `main.tex`:

- Weighted undirected graphs, balanced `k`-way graph partitioning, edge cut ratio, Internal Edge
  Ratio (`IER`), and Neighbor-to-Neighbor Average ID Distance (`AID`) (§2.1, §4).
- Fennel objective, Cuttana Buffer Score (`CBS`), and the four buffer scoring functions (`ANR`,
  `HAA`, `NSS`, `CMS`), including range bounds, monotonicity during streaming and batch
  construction, hub-bypass sharpness for `HAA`, qualitative `HAA`-vs-`CBS` decoupling, and score
  discretization (§2.2, §3.2–3.3).
- Algorithm 2 (`alg:bucket_pq_universal`): exact computable Bucket Priority Queue (`Insert`,
  `IncreaseKey`, `ExtractMax`), representation invariant preservation, monotonicity sharpness,
  worst-case `O(B)` scan bound, and optimality bridge to
  `Cslib.DataStructure.PriorityQueue.IndexedMinPQ` (§3.2).
- Compact batch model graph `G_B`, exact cut-increment equivalence theorem, batch-partition
  optimality equivalence, and additive block-weight balance update (§3.4).
- Algorithm 1 (`alg:buffcut`): sequential one-pass BuffCut packaged as an upstream
  `Cslib.Streaming.Algorithm`, invariant preservation (bounded buffer `|Q| ≤ Q_max`, bounded
  batch `|B| ≤ δ`, hub bypass `∀ v ∈ Q, d(v) ≤ D_max`), complete valid `k`-partition output on
  every permutation stream, the `O(m)` total priority-update bound (at most one `IncreaseKey` per
  undirected edge), and PQ operation bounds (§3.1–3.2).
- Multi-pass restreaming packaged as an upstream `Cslib.Streaming.MultiPass`, showing complete
  valid `k`-partition output with zero priority-queue operations on passes `≥ 2` (§3.5).

Empirical benchmark measurements, plots, dataset tables, and C++ multi-threaded pipeline
timings in Sections 3.5 and 4 are experimental evaluations rather than mathematical claims and
are outside the scope of formal proof.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2602_21248.Defs` | `WeightedGraph`, `k`-partition, `IsBalanced`, `edgeCutWeight`, `edgeCutRatio`, `Cslib.WeightedCut` bridge, `internalEdgeRatio` (`IER`), `aidVertex`/`aidGraph` (`AID`), partial blocks |
| `Papers.arxiv_2602_21248.BufferScores` | `fennelScore`, `fennelAssign`, `normDeg`, `anr`, `cbs`, `haa`, `nss`, `cms`, `discretizeScore`, boundedness, monotonicity, hub-bypass sharpness, `HAA`-vs-`CBS` decoupling |
| `Papers.arxiv_2602_21248.BucketPQ` | Algorithm 2 `BucketPQ`, `Valid`, `empty`, `insert`, `increaseKey`, `scanTop`, `extractMax`, `O(B)` scan bound, monotonicity sharpness, `IndexedMinPQ` bridge |
| `Papers.arxiv_2602_21248.BatchModel` | Section 3.4 `BatchVertex`, `batchModelWeight`, `batchModelNodeWeight`, `batchModelCutMin`, `extendAssign`, `modelEdgeCutWeight`, exact cut-increment equivalence, optimality, balance update |
| `Papers.arxiv_2602_21248.BuffCut` | Algorithm 1 `BuffCutConfig`, `BuffCutState`, `hubAssign` (`fennelAssign`), `batchAssign` (`BuildBatchModel` + `mlPartition`), `stepNode`, `flush`, `streamingAlg`, `Inv`, `updateEvents_le_edgeFinset_card`, `complete_partition`, `pq_operation_bounds` |
| `Papers.arxiv_2602_21248.Restreaming` | Section 3.5 `RestreamState`, `restreamingAlg` (`Cslib.Streaming.MultiPass`), `restream_step_preserves_pass1`, `restreaming_complete_and_no_buffer` |
| `Papers.arxiv_2602_21248.Witnesses` | Concrete 6-vertex non-degenerate intended-domain witnesses jointly inhabiting all main theorems |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2602_21248`. Line numbers refer to
`main.tex` (`arXiv:2602.21248`).

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1 Weighted graph `G = (V, E)`, `c`, `ω` (`L153`) | `WeightedGraph`, `WeightedGraph.unitWeighted`, `weightedDegree`, `two_mul_totalEdgeWeight` |
| §2.1 Balanced `k`-partition, `E_cut`, `L_max` (`L154`) | `blockSet`, `pairwiseDisjoint_blockSet`, `biUnion_blockSet`, `blockWeight`, `maxBlockWeight`, `IsBalanced`, `edgeCutWeight`, `two_mul_edgeCutWeight_eq_sum_cutWeight` |
| §2.1 Eq. `aid` (`L168-172`): `AID_v`, graph `AID` | `adjAbsDiffSum`, `sortedNeighborPos`, `aidVertex`, `aidGraph`, `aidVertex_eq_span_div_degree`, `aidVertex_ge_of_degree_pos`, `aidVertex_le_span_bound` |
| §2.2 Fennel objective `g(v, V_i)` (`L178`) | `fennelScore`, `fennelAssign`, `fennelScore_le_fennelAssign` |
| §2.2 Eq. `score:cbs` (`L182-185`): `CBS(v)` | `cbs`, `cbs_eq_sum_partialBlock`, `cbs_le_one_add`, `cbs_mono`, `cbs_sub_cbs` |
| §3 Algorithm 1 `alg:buffcut` (`L190-243`) | `BuffCutConfig`, `BuffCutState`, `BuffCutConfig.hubAssign`, `BuffCutConfig.batchAssign`, `BuffCutConfig.stepNode`, `BuffCutConfig.flush`, `BuffCutConfig.streamingAlg`, `BuffCutConfig.inv_state`, `BuffCutConfig.complete_partition` |
| §3.2 Algorithm 2 `alg:bucket_pq_universal` (`L275-312`) | `BucketPQ`, `BucketPQ.Valid`, `BucketPQ.empty`, `BucketPQ.insert`, `BucketPQ.increaseKey`, `BucketPQ.scanTop`, `BucketPQ.extractMax`, `BucketPQ.valid_insert`, `BucketPQ.valid_increaseKey`, `BucketPQ.extractMax_spec`, `BucketPQ.extractMax_achieves_indexedMinPQ_minKey` |
| §3.2 `O(m)` updates, ≤ 1 update per edge (`L314-316`) | `BuffCutConfig.updateEvents_le_edgeFinset_card`, `BuffCutConfig.pq_operation_bounds` |
| §3.2 Discretization `idx(v)` (`L285, L320`) | `discretizeScore`, `discretizeScore_val`, `discretizeScore_mono` |
| §3.2 Monotonicity of buffer scores (`L323`) | `anr_mono`, `cbs_mono`, `haa_mono`, `nss_mono_add_assigned`, `nss_mono_add_buffered`, `nss_mono_evict_to_batch`, `cms_mono`, `haa_strictAnti_of_hub`, `BucketPQ.not_valid_increaseKey_of_decrease` |
| §3.3 Eq. `score:anr` (`L361-365`): `ANR(v)` | `anr`, `anr_eq_sum_partialBlock`, `anr_nonneg`, `anr_le_one`, `anr_mono` |
| §3.3 Eq. `score:haa` (`L369-374, L396-399`): `HAA(v)` | `haa`, `haa_nonneg`, `haa_le_max_one_theta`, `haa_mono`, `haa_sub_haa`, `haa_anr_weight_strictAnti`, `haa_at_hub_threshold`, `haa_le_cbs` |
| §3.3 Eq. `score:nss` (`L380-384`): `NSS_η(v)` | `nss`, `nss_eq_sum_partialBlock`, `nss_nonneg`, `nss_le_one`, `anr_le_nss`, `nss_mono_add_assigned`, `nss_mono_add_buffered`, `nss_mono_evict_to_batch` |
| §3.3 Eq. `score:cms` (`L388-393`): `CMS(v)` | `cms`, `cms_nonneg`, `cms_le_anr`, `cms_le_one`, `anr_div_k_le_cms`, `cms_mono` |
| §3.4 Batch model graph `G_B` (`L401-405`) | `BatchVertex`, `card_batchVertex`, `batchModelWeight`, `batchModelNodeWeight`, `batchModelCutMin`, `batchModelCutMin_optimal`, `batchModelWeight_aux_pos_iff`, `batchModelWeight_unit_aux_eq_card`, `batch_cut_increment_eq_model_cut`, `batch_optimal_partition_iff`, `setNodeWeight_partialBlock_extendAssign` |
| §3.5 Restreaming (`L415, L649`) | `RestreamState`, `BuffCutConfig.restreamingAlg`, `BuffCutConfig.restream_step_preserves_pass1`, `BuffCutConfig.restreaming_complete_and_no_buffer` |
| §4 Edge cut ratio (`L534`) | `edgeCutRatio`, `edgeCutRatio_nonneg`, `edgeCutRatio_le_one` |
| §4 Eq. `eq:internal_edge_ratio` (`L535-540`): `IER(B)` | `internalEdgeWeight`, `internalEdgeRatio`, `sum_weightedDegree_eq_two_mul_internal_add_cutWeight`, `internalEdgeRatio_nonneg`, `internalEdgeRatio_le_one`, `internalEdgeRatio_add_boundary_eq_one`, `internalEdgeRatio_eq_one_iff`, `internalEdgeRatio_eq_zero_of_indep` |

## Upstream Reuse

This formalization directly builds on:

- `Mathlib.Combinatorics.SimpleGraph.{Basic,Finite,DegreeSum}` (`SimpleGraph`, `neighborFinset`,
  `degree`, `edgeFinset`, `Dart`).
- `Mathlib.Algebra.Order.Round` (`round`) and `Mathlib.Analysis.SpecialFunctions.Pow.Real`
  (`Real.rpow`).
- `CslibFrontier.Foundations.Combinatorics.WeightedCut` (`Cslib.WeightedCut.cutWeight`).
- `CslibFrontier.DataStructure.PriorityQueue.Spec`
  (`Cslib.DataStructure.PriorityQueue.IndexedMinPQ`).
- `CslibFrontier.Computability.Streaming.{Basic,MultiPass}` (`Cslib.Streaming.Algorithm`,
  `Cslib.Streaming.MultiPass`).

## Structural Sharpness & Algorithmic Invariants

- **Sharpness of hub bypass and score monotonicity**: Two structural conditions stated in the
  prose of Section 3.2 (`main.tex:271, 323`) are proved mathematically necessary as well as
  sufficient:
  1. `haa_strictAnti_of_hub` proves that for `d(v) > D_max` (`D_max > 0`, `θ > 0`), assigning a
     new neighbor of `v` strictly *decreases* `HAA(v)`. Bypassing the priority buffer for hubs
     (`d(v) > D_max`) is therefore essential for `HAA` monotonicity on buffered nodes.
  2. `BucketPQ.not_valid_increaseKey_of_decrease` proves that applying Algorithm 2's
     `IncreaseKey` with a strictly smaller bucket index `b' < b` on the unique top-bucket element
     violates the top-pointer invariant `ρ = max {b | Buckets[b] ≠ ∅}`.
- **Algorithm 1 `while`-loop invariant**: Because `|Q| < Q_max` and `|B| < δ` are maintained
  as loop invariants at the start of every node arrival (`BuffCutConfig.Inv`), inserting a single
  node raises `|Q|` to at most `Q_max`, so the `while |Q| = Q_max and |B| < δ` eviction loop
  (`main.tex:214-220`) executes at most once per arrival.
