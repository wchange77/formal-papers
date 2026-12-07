# Sync Without Guesswork: Incomplete Time Series Alignment (`arXiv:2512.18238`)

This package formalizes in Lean 4 the mathematical definitions, exact problem formulation, composing algorithms, and approximation-ratio guarantees of *"Sync Without Guesswork: Incomplete Time Series Alignment"* (compiled title in `main.tex:43`: *"Sync Without Guesswork: Incomplete Multivariate Time Series Alignment"*, `arXiv:2512.18238`). All declarations live inside `namespace Papers.arxiv_2512_18238` and are proved unconditionally under standard Lean axioms with zero `sorry`. In particular, the weighted $k$-set packing approximation guarantee of Chandra and Halldórsson (2001) used in Proposition 1 is proved in full from first principles without external axioms.

## Source & Attribution

- **Title**: *Sync Without Guesswork: Incomplete Time Series Alignment*
- **Author(s)**: Ding Jia, Jingyu Zhu, Yu Sun, Aoqian Zhang, Shaoxu Song, Haiwei Zhang, Xiaojie Yuan
- **Copyright**: Copyright © 2025 Ding Jia, Jingyu Zhu, Yu Sun, Aoqian Zhang, Shaoxu Song, Haiwei Zhang, Xiaojie Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18238 (`arXiv:2512.18238`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2512_18238/Defs.lean`: Core carriers (`IncompleteTimeSeries`, `AlignedTuple`, `TimeSeriesModel`, `WeightParams`), Definitions 1–7 (`Θ`, `Φ`, `Δ`, `W`), Problem 1 feasibility and optimality, combinatorial conflict and clique-size bounds, and Algorithm 1 (`exactCompose`).
- `Papers/arxiv_2512_18238/WeightedSetPacking.lean`: Self-contained proof of the Chandra–Halldórsson (2001) `BestImp` local-search algorithm for weighted $m$-set packing (`3 / (2(m + 1))`) and **Proposition 1**.
- `Papers/arxiv_2512_18238/GreedyExpectation.lean`: **Lemma 1** (conflict index upper bound `max + β`), sequential maximal-clique extraction (`takeClique`), Greedy composition and **Proposition 2**, and Expectation composition (both full and conflict-pruned scores) and **Proposition 3**.
- `Papers/arxiv_2512_18238/Witnesses.lean`: Joint intended-domain non-vacuity witness across all headline results, exact and algorithmic sharpness witnesses for Proposition 2, and compiling counterexamples supporting the formalization notes below.

## Mapping from Paper to Lean

All Lean declarations reside in `namespace Papers.arxiv_2512_18238`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 & Eq. (1) (`main.tex:128-133`): Timestamp similarity `Θ(r)` | `timestampSimilarity` |
| Definition 2 (`main.tex:135-137`): Time constraint `Θ(r) ≤ θ` | `SatisfiesTimeConstraint`, `satisfiesTimeConstraint_iff` |
| Definition 3 & Eq. (2) (`main.tex:139-145`): Position similarity `Φ(r)` | `positionSimilarity` |
| Definition 4 (`main.tex:147-149`): Position constraint `Φ(r) ≤ β` | `SatisfiesPositionConstraint`, `satisfiesPositionConstraint_iff` |
| Definition 5 & Eq. (3) (`main.tex:151-159`): Model consistency `Δ(R_m, M)` | `nonMissingCount`, `seriesMax`, `seriesMin`, `seriesRange`, `normFactor`, `entryLoss`, `seriesNMAE`, `modelConsistency` |
| Definition 6 (`main.tex:162-164`): Model constraint `Δ(R_m, M) ≤ δ` | `SatisfiesModelConstraint`, `satisfiesModelConstraint_iff` |
| Definition 7 & Eq. (4) (`main.tex:169-183`): Tuple weight `W(r)` | `nonMissingInTuple`, `pairCount`, `positionDistance`, `tupleWeight`, `weightMinFormula`, `weightMaxFormula`, `theoreticalMinWeight`, `theoreticalMaxWeight` |
| Problem 1 (`main.tex:186-198`): Incomplete time series alignment | `Conflicts`, `PairwiseNonConflicting`, `candidateSet`, `IsFeasibleAlignment`, `totalWeight`, `IsOptimalAlignment` |
| Algorithm 1 (`main.tex:225-254`): Exact `Time Series Compose` | `feasibleAlignments`, `exactCompose`, `exactCompose_isOptimal` |
| Weighted Set Packing / `BestImp` (`main.tex:260-267`) | `IsGreedyPacking`, `greedyInit`, `greedyInit_isGreedyPacking`, `clawNeighbors`, `IsClaw`, `IsBestImpStep`, `IsBestImpTerminal`, `IsBestImpTrace`, `IsBestImpResult`, `exists_bestImpResult` |
| **Proposition 1** (`main.tex:268-270, 733-734`): `3 / (2(m + 1)) ≤ W_M / W_O ≤ 1` | `weighted_set_packing_bestImp_ratio`, `proposition_1_weighted_set_packing_ratio` |
| Clique size bound (`main.tex:311`): `|G| ≤ (4β + 1)^m` | `card_clique_le_four_mul_beta_add_one_pow` |
| Algorithm 2 / Greedy (`main.tex:280-309`) | `takeClique`, `greedyComposeAux`, `greedyCompose`, `greedyCompose_isMaximalPacking` |
| **Proposition 2** (`main.tex:313-316, 735-751`): `(⌈N/m⌉ · W_min) / (N · W_max) ≤ W_G / W_O ≤ 1` | `card_le_mul_card_of_maximal_packing`, `ceil_div_le_card_of_maximal_packing`, `proposition_2_greedy_ratio`, `proposition_2_greedy_ratio_theoretical`, `proposition_2_sharpness_exact`, `proposition_2_sharpness_greedyCompose` |
| **Lemma 1** (`main.tex:324-326, 753-754`): `r[i] ≤ max + β` | `cliqueMaxIndex`, `lemma_1_conflict_index_bound`, `lemma_1_not_conflicts_of_gt_max_add_beta` |
| Expectation strategy (`main.tex:319-328`) | `expectationFutureFull`, `expectationFutureConf`, `expectationScoreFull`, `expectationScore`, `expectationScoreFull_eq_expectationScore_add_const`, `expectationScore_le_iff_full`, `expectationComposeAux`, `expectationCompose`, `expectationCompose_isMaximalPacking` |
| **Proposition 3** (`main.tex:330-332, 755-765`): Expectation approximation ratio | `proposition_3_expectation_ratio`, `proposition_3_expectation_ratio_theoretical` |
| Joint intended-domain non-vacuity witness | `witness_joint_headline_theorems` |

## Formalization Notes

The following clarifications record minor differences between the pseudocode/statements in `arXiv:2512.18238` and the precise conditions needed for formal verification; each note is backed by a compiling theorem under standard Lean axioms in `Papers/arxiv_2512_18238/Witnesses.lean`.

1. **Model-constraint post-filtering and standing nonemptiness guards in Propositions 1–3 (`main.tex:125, 158, 267, 284, 305, 328`)**:
   The three approximation algorithms (`BestImp`, Greedy, and Expectation) construct a maximal pairwise non-conflicting packing `R_m ⊆ R_c` using only the time and position constraints and verify the model constraint `Δ(R_m, M) ≤ δ` afterwards. Because the column NMAE `L_j` sums nonnegative per-tuple errors over `R_m`, a dataset can admit a nonempty feasible optimal alignment `R_opt` while every maximal packing in `R_c` violates `Δ(R_m, M) ≤ δ`; see `Papers.arxiv_2512_18238.counterexample_model_constraint_postfilter`. Accordingly, `proposition_1_weighted_set_packing_ratio`, `proposition_2_greedy_ratio`, `proposition_2_greedy_ratio_theoretical`, `proposition_3_expectation_ratio`, and `proposition_3_expectation_ratio_theoretical` make explicit the standing domain condition `1 ≤ m` (`main.tex:125, 158`, without which `1 / m` divides by zero and `Conflicts` is vacuous so no nonempty candidate set admits a maximal packing), `R_opt.Nonempty` (so `N = R_opt.card ≥ 1` and `W_O > 0`, making the ratio `W / W_O` well-defined), and `SatisfiesModelConstraint D M δ R_m` (matching the post-check step in `main.tex:267, 305, 328`).

2. **Algorithm 1 conflict loop (`main.tex:230, 240`)**:
   In Algorithm 1 (`pseudo-exact`), the conflict flag `ψ ← True` is initialized outside the outer subset loop and the inner loop runs `j ← i to |S|`. For any `m ≥ 1`, every tuple conflicts with itself (`r ≍ r`), so checking `j = i` immediately rejects every nonempty subset; see `Papers.arxiv_2512_18238.counterexample_literal_alg1_self_conflict`. The formalization `exactCompose` follows the intended Problem 1 semantics (checking distinct pairs `r₁ ≠ r₂` independently for each subset `S ⊆ R_c`), which satisfies `exactCompose_isOptimal`.

3. **Algorithm 2 clique flushing (`main.tex:294-304`)**:
   In Algorithm 2 (`pseudo-greedy`), the loop index runs `i ← 0 to |R_c|`, resetting `G ← ∅` upon encountering a non-conflicting tuple skips adding `R_c[i]` to the next clique, and the final accumulated clique `G` is not flushed after the loop terminates. Consequently, on a singleton candidate list `[r₀]`, the literal loop leaves `r₀` buffered in `G` and returns `∅`, which is not maximal; see `Papers.arxiv_2512_18238.counterexample_literal_alg2_unflushed`. The formalization `greedyCompose` follows the intended sequential maximal-clique semantics described in `main.tex:282, 736` (via `takeClique`), ensuring `greedyCompose_isMaximalPacking` and Proposition 2.

4. **Free-tuple restoration in `BestImp` (`main.tex:263-267`)**:
   Replacing a claw's conflicting neighbors `I = clawNeighbors A Q` by `Q` can leave another tuple `u ∈ R_c \ A` completely unblocked, breaking maximality of the maintained packing (making `u` unreachable by subsequent claws centered in `A`); see `Papers.arxiv_2512_18238.counterexample_bestImp_nonmaximal_without_free_add` (a 5-tuple `n = 3, m = 2` instance on genuine `tupleWeight`). Following Chandra and Halldórsson (2001), `IsBestImpStep` permits inserting any unblocked tuple `v ∈ R_c \ A` (infinite payoff) alongside maximum-payoff claw replacements, which preserves both termination (`exists_bestImpResult`) and the `3 / (2(m + 1))` approximation guarantee (`proposition_1_weighted_set_packing_ratio`).

5. **Feasibility filtering of future candidates `E(g)` in Expectation (`main.tex:321, 323`)**:
   In the Expectation strategy, the future set `E(g)` must restrict to tuples that remain feasible with respect to tuples already committed to `R_m` (consistent with the outer feasibility filter of Algorithm 2, `main.tex:295`). If an already-infeasible tuple `z` (conflicting with an earlier selected tuple `r₁ ∈ R_m`) is retained in `E(g)`, it can inflate the score of a low-weight tuple `e₂` above an optimal tuple `s₃` and cause the resulting ratio to fall strictly below the Proposition 3 lower bound; see `Papers.arxiv_2512_18238.counterexample_expectation_infeasible_future`. Filtering future candidates against `R_m` yields `expectationCompose`, for which Proposition 3 (`proposition_3_expectation_ratio`) holds unconditionally.

6. **Proposition 2 sharpness construction (`main.tex:739-751`)**:
   In `main.tex:749`, the lower-bound tightness gadget sets `W(m₁) = W(m₂) = W_min` and `W(s) = W_max` for all `s ∈ S`. Under `tupleWeight`, if `m₁` conflicts with `m` pairwise non-conflicting tuples whose entries are all non-missing, then every entry of `m₁` is also non-missing, so attaining `p(m₁) = 0` simultaneously with `p(s) = m.choose 2` requires either `k₁ = 0` or using the realized candidate minimum `wMin` (`p_min, d_max` over `R_c`). Moreover, breaking equal-weight ties in `{m₁, m₂}` in favor of `m₁` is implicit in `main.tex:749`. Both forms of tightness are formalized: exact equality with `theoreticalMinWeight` and `theoreticalMaxWeight` at `k₁ = 0` (`proposition_2_sharpness_exact`), and algorithmic tightness of `greedyCompose` within arbitrary `ε > 0` at `k₁ = ε > 0` without any tie-breaking assumption (`proposition_2_sharpness_greedyCompose`).
