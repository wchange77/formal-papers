# CS-PQ: Cache-Friendly SIMD Product Quantization for Large-Scale ANNS Index Construction

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, ranking-oriented distance
reformulation, centroid-parallel SIMD algorithm (Algorithm 1), and chunk-centric blocked execution
organization of *CS-PQ: Cache-Friendly SIMD Product Quantization for Large-Scale ANNS Index
Construction* (`arXiv:2605.25521`).

## Source & Attribution

- **Title**: *CS-PQ: Cache-Friendly SIMD Product Quantization for Large-Scale ANNS Index Construction*
- **Author(s)**: Y. T. Ma, K. C. Huang, X. K. Jiang, M. L. Wang, X. Yao, R. H. Chen, G. Zhang, Z. L. Shao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.25521 (`arXiv:2605.25521`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, algebraic identities, algorithm semantics, and
correctness proofs in `main.tex` (`arXiv:2605.25521`) inside
`namespace Papers.arxiv_2605_25521`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Empirical hardware experiments in Section 5 (construction time,
Recall@10, microbenchmarks, ablations, IPC, and LLC MPKI measurements) are experimental evaluations
outside the mathematical formalization.

### Formalized Components

1. **Product Quantization Definitions & Deterministic Selection (`Defs.lean`)**:
   - Subspace vector partitioning `subvector` / `concatSubvectors` on
     `EuclideanSpace ℝ (Fin (M * d_s))` with block-orthogonal squared-norm and squared-distance
     decompositions (Section 2.1, Eq. (1)).
   - Per-subspace codebooks `SubspaceCodebook`, full codebooks `PQCodebook`, AoS matrix
     `codebookMatrix`, transposed SoA layout `transposedCodebook`, offline bias terms
     `centroidBias` (`b_l = (1/2) ‖c_l‖²`), and ranking score `rankingScore`
     (`s(v, c) = (1/2) ‖c‖² - ⟨v, c⟩`).
   - Minimizer sets `argMinSet` and deterministic smallest-index selection `detArgMin` (built on
     `Mathlib.Data.List.MinMax` and `CslibFrontier.Foundations.Data.List.ArgMin`), matching the
     tie-breaking specification of Section 4.2 (Algorithm 1 lines 23–26).
2. **Ranking-Oriented Distance Reformulation (`RankingReformulation.lean`)**:
   - Standard squared Euclidean distance expansion `sqDist_eq_expand` (Section 3.2 Eq. (5),
     Section 4.4 `eq:l2-expand`).
   - Exact affine identity `sqDist_eq_norm_sq_add_two_mul_rankingScore` (`D_k = ‖v‖² + 2 S_k`) and
     strict/weak/tie order equivalences `sqDist_lt_iff_rankingScore_lt`,
     `sqDist_le_iff_rankingScore_le`, and `sqDist_eq_iff_rankingScore_eq` (Section 4.4,
     Correctness).
   - Shift invariance `argMinSet_sqDist_sub_const` / `detArgMin_sqDist_sub_const`
     (`eq:ranking-invariance`), elimination of `‖v‖²` (`argMinSet_sqDist_eq_no_vecNorm` /
     `detArgMin_sqDist_eq_no_vecNorm`, `eq:score-no-v2`), offline/online split
     `subspaceEncode_eq_detArgMin_bias_sub_inner`, exact subspace and full-vector code identity
     (`subspaceEncodeReformulated_eq_subspaceEncode`, `pqEncodeReformulated_eq_pqEncode`), and
     global Cartesian-product squared quantization error optimality (`pqEncode_minimizes_sqDist`,
     `pqReconstruct_isMinimizer_iff`).
3. **Algorithm 1: Centroid-Parallel SIMD Computation (`CentroidParallelSIMD.lean`)**:
   - Exact lane-level model of `VecZero`, `VecBroadcast`, `VecLoad`, `FMA`, vector subtraction,
     `VecArgMin`, inner dimension FMA loop `simdAccumBlock`, block score `simdBlockScore`, running
     minimum state `SIMDMinState`, deterministic update `simdUpdateState`, and outer centroid-block
     loop `simdCentroidParallel` (`alg:simd-accum`, Section 4.2).
   - Proofs that FMA accumulation yields exact inner products (`simdAccumBlock_eq_inner`), block
     scores equal `rankingScore` (`simdBlockScore_eq_rankingScore`), the update operator equals
     `min` in `(WithTop ℝ) ×ₗ Fin K` (`simdCombineState_toLex`, giving associativity and
     commutativity), Algorithm 1 returns the exact baseline PQ code
     (`simdCentroidParallel_eq_subspaceEncode`), output is invariant across SIMD widths
     (`simdCentroidParallel_width_invariant`), and the `(K / w) * d_s` vector FMAs cover all
     `K * d_s` scalar multiply-adds (`simdCentroidParallel_fma_count`).
   - Masked-tail generalization `simdCentroidParallelMasked` valid for all `w > 0` and `K > 0`
     without assuming `w ∣ K` (`simdCentroidParallelMasked_eq_subspaceEncode`).
4. **Chunk-Centric Blocked Execution & Non-Degenerate Witnesses (`ChunkCentricExecution.lean`)**:
   - Explicit three-level chunk-centric loop (`csPQProcessChunkInBlock`, `csPQProcessBlock`,
     `csPQConstruct`) streaming blocks of `B` vectors against fixed per-chunk transposed codebooks
     and biases (Section 4.3).
   - End-to-end equivalence `csPQConstruct_eq_pqConstructBaseline`, block-size and SIMD-width
     invariance `csPQConstruct_block_width_invariant`, corpus-wide squared quantization error
     optimality `csPQConstruct_minimizes_corpus_sqDist`, working-set vs. distance-table footprint
     comparison `csPQ_workingSet_lt_distanceTable`, masked-tail execution equivalence
     `csPQConstructMasked_eq_pqConstructBaseline`, and concrete non-degenerate witnesses
     `csPQ_nondegenerate_witness` and `csPQ_masked_tail_witness`.

## Source Correspondence (`arXiv:2605.25521`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_25521` |
| :--- | :--- |
| §2.1 Eq. (1) vector partition (`main.tex:259-263`) | `subvector`, `concatSubvectors`, `norm_sq_eq_sum_subvector` |
| §2.1 Eq. (2) codebooks (`main.tex:264-267`) | `SubspaceCodebook`, `PQCodebook` |
| §2.1 Eq. (3) `eq:pq-assign` (`main.tex:269-273`) | `detArgMin`, `subspaceEncode` |
| §2.1 Eq. (4) full PQ code (`main.tex:276-278`) | `pqEncode`, `pqReconstruct`, `pqEncode_minimizes_sqDist` |
| §3.2 Eq. (5) & §4.4 `eq:l2-expand` (`main.tex:353-359, 712-716`) | `sqDist_eq_expand` |
| §4.2 SoA transposed codebook (`main.tex:421, 506-519`) | `codebookMatrix`, `transposedCodebook`, `transposedCodebook_apply` |
| §4.2 Algorithm 1 `alg:simd-accum` (`main.tex:414-465`) | `simdAccumBlock`, `simdBlockScore`, `simdUpdateState`, `simdCentroidParallel` |
| §4.2 FMA inner-product & block-score correctness (`main.tex:521-538`) | `simdAccumBlock_eq_inner`, `simdBlockScore_eq_rankingScore` |
| §4.2 Deterministic tie-breaking & reproducibility (`main.tex:540-550`) | `simdCombineState_toLex`, `simdCentroidParallel_eq_subspaceEncode`, `simdCentroidParallel_width_invariant` |
| §4.3 Chunk-centric blocked execution (`main.tex:568-670`) | `csPQProcessChunkInBlock`, `csPQProcessBlock`, `csPQConstruct`, `csPQConstruct_eq_pqConstructBaseline` |
| §4.3 Working-set vs. distance-table footprint (`main.tex:595-648`) | `csPQ_workingSet_lt_distanceTable` |
| §4.4 `eq:pq-argmin` (`main.tex:698-702`) | `subspaceEncode`, `argMinSet` |
| §4.4 `eq:ranking-invariance` (`main.tex:732-737`) | `argMinSet_sqDist_sub_const`, `detArgMin_sqDist_sub_const` |
| §4.4 `eq:score-no-v2` (`main.tex:740-743`) | `argMinSet_sqDist_eq_no_vecNorm`, `detArgMin_sqDist_eq_no_vecNorm` |
| §4.4 `eq:score-reform` & offline bias (`main.tex:746-750, 777-786`) | `centroidBias`, `rankingScore`, `subspaceEncode_eq_detArgMin_bias_sub_inner` |
| §4.4 Correctness proof (`main.tex:759-773`) | `sqDist_eq_norm_sq_add_two_mul_rankingScore`, `sqDist_lt_iff_rankingScore_lt`, `subspaceEncodeReformulated_eq_subspaceEncode`, `pqEncodeReformulated_eq_pqEncode` |

## Module Structure

- `Papers/arxiv_2605_25521.lean`: public re-export umbrella for the package.
- `Papers/arxiv_2605_25521/Defs.lean`: deterministic argmin, subspace vector partitioning, codebooks,
  transposed SoA matrices, offline biases, transformed scores, and PQ encoders.
- `Papers/arxiv_2605_25521/RankingReformulation.lean`: distance expansion, ranking invariance,
  exact ranking-score correctness, and global Cartesian-product optimality.
- `Papers/arxiv_2605_25521/CentroidParallelSIMD.lean`: Algorithm 1 SIMD primitives, FMA inner-product
  accumulation, lexicographic reduction, exact correctness, width invariance, and masked tails.
- `Papers/arxiv_2605_25521/ChunkCentricExecution.lean`: chunk-centric blocked execution equivalence,
  corpus quantization error optimality, working-set comparison, and non-degenerate witnesses.

## Formalization Notes

- **Indexing convention**: Section 2.1 (`main.tex:265-273`) and Algorithm 1 (`main.tex:425-465`)
  write 1-based centroid indices `[1, k]`, while Section 4.4 (`main.tex:695-702`) writes 0-based
  indices `[0, K - 1]`. This formalization uses 0-based `Fin K` indexing throughout, preserving the
  exact smallest-index tie-breaking rule of Section 4.2.
- **Exact real arithmetic**: All mathematical statements in Sections 2.1, 4.2, and 4.4 are
  formalized over `ℝ` (`EuclideanSpace ℝ (Fin d_s)`). Floating-point rounding behavior of the
  `float32` prototype in Section 5 is outside the exact real-arithmetic claims of Section 4.
- **SIMD width divisibility**: Algorithm 1 iterates in full width-`w` slices (`l` stepping by `w`),
  which aligns directly with standard configurations where `w ∣ K` (e.g., `K = 256` with AVX2
  `w = 8` or AVX-512 `w = 16`). In addition to `simdCentroidParallel` (taking `w ∣ K`), we include
  masked-tail variants (`simdCentroidParallelMasked`, `csPQConstructMasked`) that handle arbitrary
  `w > 0` and `K > 0` without divisibility constraints.
