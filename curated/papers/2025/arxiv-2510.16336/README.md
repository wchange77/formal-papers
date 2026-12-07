# A (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates (`arXiv:2510.16336`)

## Source & Attribution

- **Title**: *A (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates*
- **Author(s)**: Pachara Sawettamalya, Huacheng Yu
- **Copyright**: Copyright © 2025 Pachara Sawettamalya, Huacheng Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16336 (`arXiv:2510.16336`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, intermediate claims, algorithms, and headline theorems of Pachara Sawettamalya and Huacheng Yu, *"A (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates"* (`arXiv:2510.16336`), in Lean 4 under namespace `Papers.arxiv_2510_16336`. Every theorem — including the external building blocks cited in the paper (Vandermonde $s$-sparse recovery, the Ahn–Guha–McGregor spanning-forest sketch $\mathcal{M}_0$, and the Karger–Stein $2$-approximate minimum-cut counting bound) — is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Main Results & Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2510_16336` | Module |
| :--- | :--- | :--- |
| Definition 1.1 ($k$-Connectivity Certificate, `main.tex:136-142`) | `ConnectivityCertificate`, `IsConnectivityCertificate`, `isConnectivityCertificate_pos_iff`, `isConnectivityCertificate_neg_iff` | `Defs.lean` |
| Problem 1.2 ($k$-Connectivity Certificate in Dynamic Streams, `main.tex:147-149`) | `GraphStreamUpdate`, `IsValidGraphStream`, `streamGraph`, `DynamicConnectivityProblem` | `Defs.lean` |
| Theorem 1.3 (`\label{main_thm}`, `main.tex:158-161`) | `connectivityStreamingAlg`, `theorem_main_thm`, `theorem_main_thm_ge_two` | `MainTheorems.lean` |
| Corollary 1.4 (`\label{main_dist}`, `main.tex:167-170`) | `DistributedSketchingProtocol`, `connectivityDistributedProtocol`, `corollary_main_dist`, `corollary_main_dist_ge_two` | `Defs.lean`, `MainTheorems.lean` |
| Definition 2.1 (`SupportFind`, `main.tex:204-208`) | `VectorUpdate`, `applyVectorUpdates`, `vectorSupport`, `IsSupportFindAnswer` | `Defs.lean` |
| Lemma 2.2 (`\label{lem:find_support}`, `main.tex:213-223`) | `sfEncode`, `sfUpdate`, `sfQuery`, `dens_sfQuery_err_le`, `dens_sfQuery_nonadaptive_union_le`, `lemma_find_support_space`, `lemma_find_support` | `SupportFind.lean` |
| Karger–Stein $2$-approximate min-cut count (`main.tex:421-422`) | `card_twoApproxMinCuts_le`, `card_smallCuts_le_sixteen_mul_pow_four` | `ApproximateMinCuts.lean` |
| AGM spanning-forest sketch $\mathcal{M}_0$ (`main.tex:310, 330, 385`) | `agmEncode`, `agmQuery`, `dens_agmQuery_err_le`, `agm_space_bound` | `SpanningForestRound.lean`, `SpanningForestSketch.lean` |
| Table 1 & dynamic edge updates (`main.tex:302-324`) | `ConnSeed`, `ConnVertexSketch`, `ConnSketchState`, `connEncode`, `connStreamUpdate`, `foldl_connStreamUpdate_eq` | `ConnectivitySketch.lean` |
| Claim 3.1 (sketch size, `main.tex:328-336`) | `connVertexBits`, `connSeedBits`, `connTotalBits`, `card_connSketchState_le_two_pow`, `claim_sketch_size`, `claim_sketch_size_ge_two` | `ConnectivitySketch.lean` |
| Algorithm 1 (`\label{alg:k-conn-sketch}`, `main.tex:370-404`) | `smallCuts`, `queryCutEdges`, `queryRound`, `queryLoop`, `queryCertificate` | `ConnectivitySketch.lean` |
| Claim 3.2 (`\label{clm:correctness_positive}`, `main.tex:411-430`) | `claim_correctness_positive` | `ConnectivitySketch.lean` |
| Claim 3.3 (`\label{clm:correctness_negative}`, `main.tex:434-457`) | `claim_correctness_negative`, `dens_queryCertificate_err_le` | `ConnectivitySketch.lean` |

## Upstream Reuse & Formalization Choices

- **Upstream libraries reused**:
  - `Mathlib`: `SimpleGraph.IsEdgeConnected`, `SimpleGraph.exists_isAcyclic_reachable_eq_le`, `Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero` (Vandermonde invertibility), `Nat.exists_prime_lt_and_le_two_mul` (Bertrand's postulate), `Polynomial.card_roots'`.
  - `Cslib` & `CslibFrontier`: `Cslib.Streaming.Algorithm`, `Cslib.Streaming.Randomized`, `Cslib.Streaming.Randomized.SpaceLE`, `Cslib.Streaming.Randomized.Solves`, `Cslib.WeightedCut.minCut`, `Cslib.WeightedCut.cutWeight`, Karger contraction (`CslibFrontier.Algorithms.Lean.Karger.Contraction`), $k$-wise independent polynomial hashing (`Cslib.Probability.isKWiseIndependentHash_polynomialHash`), and Schmidt–Siegel–Srinivasan concentration (`Cslib.Probability.dens_abs_sum_sub_expect_le`).
- **General $k$ and $k = 1$ logarithm convention**: Section 3 notes that $k = 2^R$ is assumed for simplicity and lifted to general $k \ge 1$ (`main.tex:301`). Our construction caps the effective target at $\min(k, n)$ (since every simple graph on $n \ge 2$ vertices has minimum cut strictly less than $n$) and sets $R = \lceil \log_2 \min(k, n) \rceil$, handling all $n \ge 2$ and $k \ge 1$ uniformly. For the space bound, `claim_sketch_size`, `theorem_main_thm`, and `corollary_main_dist` use $\log(\max(2, k))$ for all $k \ge 1$ (since literal $\log 1 = 0$ would drop the $\log^3 n$ AGM term at $k = 1$, matching Section 4's note that AGM uses $O(n \log^3 n)$ bits at $k = 1$), while `claim_sketch_size_ge_two`, `theorem_main_thm_ge_two`, and `corollary_main_dist_ge_two` recover the exact literal expression $\max\{k, \log n \log k\}$ for all $k \ge 2$.
- **All-$n \ge 2$ failure bound**: Setting `roundDelta n k := min (n⁻¹ ^ 10) (1 / (32 * max R 1 * n ^ 9))` satisfies Table 1's $n^{-10}$ per-query error while ensuring the union bound $\le n^{-5}$ holds unconditionally for every $n \ge 2$ without an implicit asymptotic threshold on $n$.
- **Non-vacuity witnesses**: `MainTheorems.lean` includes explicit witnesses on `Fin 4` covering positive instances (`witness_positive_complete4`), connected negative instances (`witness_negative_cycle4`), disconnected negative instances (`witness_negative_disconnected4`), valid dynamic streams with both insertions and deletions (`witness_valid_dynamic_stream`), and `SupportFind` (`witness_support_find`).

## Module Structure

- `Papers/arxiv_2510_16336.lean` — root umbrella exporting all package modules.
- `Papers/arxiv_2510_16336/Defs.lean` — core definitions (Definitions 1.1 & 2.1, Problem 1.2, cut/edge-connectivity equivalences, signed vertex incidence vectors, distributed sketching protocol).
- `Papers/arxiv_2510_16336/SparseRecovery.lean` — deterministic Vandermonde $s$-sparse recovery and verified $1$-sparse recovery over Bertrand prime fields.
- `Papers/arxiv_2510_16336/SupportFind.lean` — `SupportFind` linear sketch and full proof of Lemma 2.2.
- `Papers/arxiv_2510_16336/ApproximateMinCuts.lean` — Karger–Stein $2$-approximate minimum-cut counting bound ($\le 16 n^4$).
- `Papers/arxiv_2510_16336/SpanningForestRound.lean` — single-round $1$-support-find layer, false-positive/recovery bounds, and bit-space bounds for the AGM sketch $\mathcal{M}_0$.
- `Papers/arxiv_2510_16336/SpanningForestSketch.lean` — multi-round Borůvka query algorithm and full correctness proof ($\le 1/(2n^6)$ error) for $\mathcal{M}_0$.
- `Papers/arxiv_2510_16336/ConnectivitySketch.lean` — hierarchical $k$-connectivity sketch, dynamic updates, Algorithm 1, and Claims 3.1, 3.2, and 3.3.
- `Papers/arxiv_2510_16336/MainTheorems.lean` — Theorem 1.3, Corollary 1.4, and concrete non-vacuity witnesses.
