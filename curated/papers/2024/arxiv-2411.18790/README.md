# Fast Schulze Voting Using Quickselect (`arXiv:2411.18790`)

A `sorry`-free Lean 4 formalization of *Fast Schulze Voting Using Quickselect* by Arushi Arora, David Eppstein, and Randy Le Huynh (`arXiv:2411.18790`, DOI `10.7155/jgaa.v30i1.3030`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fast Schulze Voting Using Quickselect*
- **Author(s)**: Arushi Arora, David Eppstein, Randy Le Huynh
- **Copyright**: Copyright © 2024 Arushi Arora, David Eppstein, Randy Le Huynh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.18790 (`arXiv:2411.18790`); DOI: https://doi.org/10.7155/jgaa.v30i1.3030
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2411_18790` and are exported via `Papers/arxiv_2411_18790.lean`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2411_18790/Defs.lean` | Strict partial orders, top-heavy and bottom-heavy orders, linear extensions, preference profiles, weighted majority digraphs, directed walks/paths, and maxmin-weight beatpath strength `beatpath`. |
| `Papers/arxiv_2411_18790/Schulze.lean` | The Schulze order, Lemma 1, Lemma 2 (and dual), Condorcet consistency, single-voter total order, McGarvey realizability (strict partial orders, exact same-parity characterization for total-order ballots, and Schulze-order realizability via weight doubling), and edge-weight perturbation tiebreaking. |
| `Papers/arxiv_2411_18790/Subroutines.lean` | Algorithm 2 (dense maxmin-weight Dijkstra from a source and to a destination), Lemma 3 (`O(m^2)` correctness and step count), Algorithm 3 (candidate pivoting), and Lemma 4 (`O(m^2)` partition correctness and step count). |
| `Papers/arxiv_2411_18790/Quickselect.lean` | Algorithm 1 (top-heavy partial-order quickselect), Algorithm 4 (Schulze quickselect), Lemma 5, Lemma 6, Corollary 1 (`R(m)` harmonic recurrence), and Theorem 1 (`R(m) = ln m + O(1)` and `T(m) = O(m^2 log m)`). |
| `Papers/arxiv_2411_18790/HighProbAndAllMaximal.lean` | Coupling with independent fair coins, Chernoff concentration via `Cslib.Probability.PMF`, Theorem 2 (high-probability `O(log m)` iterations and `O(m^2 log m)` time), Algorithm 5, and Theorem 3 (`O(k m^2 log m)` expected time for all `k` maximal elements). |
| `Papers/arxiv_2411_18790/Barriers.lean` | Section 4 barriers: Example 1 (local tiebreak cycle), Example 2 (induced-subgraph beatpath reversal on `{A, B, C}` and `{A, B}`), Example 3 (4-pool construction and `|M| = 2` boundary witness), Theorem 4 (realizability of every finite bounded strict partial order), and non-degenerate joint-hypothesis witnesses. |

## Paper-to-Lean Correspondence

Every compiled definition, algorithm, lemma, corollary, theorem, and example in `main.tex` (`arXiv:2411.18790`) is formalized:

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2411_18790.*`) |
| --- | --- |
| Def. strict partial order, top-heavy (`main.tex:58-65`) | `StrictPartialOrder`, `StrictPartialOrder.IsMaximal`, `StrictPartialOrder.IsTop`, `StrictPartialOrder.IsTopHeavy`, `StrictPartialOrder.isTopHeavy_iff_existsUnique_isMaximal` |
| Algorithm 1 (`alg:quickselect-top-heavy-partial`, `main.tex:71-80`) | `quickselectTopHeavy`, `quickselectTopHeavy_correct` |
| Def. weighted majority graph $G_{M,N,P}$ (`main.tex:89-91`) | `StrictOrderProfile`, `voteCount`, `majorityWeight`, `WeightedDigraph.majorityGraph` |
| McGarvey realizability (`main.tex:93`) | `exists_strictOrderProfile_majorityWeight`, `exists_rankingProfile_majorityWeight_iff`, `exists_rankingProfile_schulzeOrder_eq`, `not_all_antisymm_realizable_by_rankings` (see Formalization Notes) |
| Def. beatpath strength & Schulze order (`main.tex:95-99`) | `DirWalk.bottleneck`, `beatpath`, `schulzeLt`, `schulzeOrder` |
| Lemma 1 (Schulze strict partial order, `main.tex:103-105`) | `schulzeLt_asymm`, `schulzeLt_trans`, `schulzeOrder` |
| Lemma 2 (`lem:uniqueness`, `main.tex:107-110`) | `schulzeOrder_isTopHeavy_of_distinct_weights` (and dual `schulzeOrder_isBottomHeavy_of_distinct_weights`) |
| Condorcet consistency (`main.tex:112`) | `isTop_schulzeOrder_of_isCondorcetWinner` |
| Algorithm 2 (`alg:single-source-max-weight-paths`, `main.tex:130-143`) | `denseMaxminDijkstra`, `denseMaxminDijkstraDest` |
| Lemma 3 (`lem:dense-dijkstra`, `main.tex:122-125`) | `denseMaxminDijkstra_correct`, `denseMaxminDijkstraDest_correct`, `denseMaxminDijkstra_steps_eq`, `denseMaxminDijkstra_steps_isBigO` |
| Algorithm 3 (`alg:single-pivot`, `main.tex:158-166`) | `PivotResult`, `schulzePivot` |
| Lemma 4 (`lem:schulze-pivot`, `main.tex:150-153`) | `mem_schulzePivot_less_iff`, `mem_schulzePivot_incomp_iff`, `mem_schulzePivot_greater_iff`, `schulzePivot_partition`, `schulzePivot_steps_le`, `schulzePivot_steps_isBigO` |
| Algorithm 4 (`alg:quickselect-schulze`, `main.tex:175-189`) | `QuickselectRun`, `quickselectLoop`, `quickselectSchulze` |
| Lemma 5 (`main.tex:193-195`) & remark (`main.tex:191`) | `quickselectSchulze_correct`, `maximal_eq_maximal_in_incomp` |
| Lemma 6 (`lem:iter-size`, `main.tex:211-215`) | `quickselectNextSet`, `quickselect_iter_size_prob` |
| Corollary 1 (`cor:recurrence`, `main.tex:221-228`) | `recR`, `worstCaseIters`, `worstCaseIters_eq_recR`, `worstCaseIters_recurrence` |
| Theorem 1 (`main.tex:238-240`) | `recR_eq_harmonic_sub_half`, `worstCaseIters_asymptotic`, `expectedSchulzeSteps_le`, `worstCaseTime_isBigO` |
| Theorem 2 (`main.tex:261-263`) | `prob_halving_ge_half`, `prob_loop_iters_gt_le_binomLtProb`, `binomLtProb_le_chernoff`, `quickselectSchulze_high_prob_iters`, `quickselectSchulze_high_prob_steps` |
| Algorithm 5 (`main.tex:295-306`) | `maximalElements`, `allMaximalLoop`, `allMaximalSchulze` |
| Theorem 3 (`thm:all-maximal`, `main.tex:287-290`) | `allMaximalSchulze_correct`, `allMaximalSchulze_expected_steps_le`, `allMaximalSchulze_expected_steps_O` |
| Example 1 (`main.tex:320-353`, Fig. 1, Table 1) | `example1Profile`, `example1Graph`, `example1_majorityGraph_eq`, `example1_beatpaths`, `example1_schulzeOrder`, `example1LocalTiebreak`, `example1_local_tiebreak_cycle` |
| Edge-weight perturbation tiebreaking (`main.tex:355`) | `perturbGraph`, `perturbGraph_hasDistinctWeights`, `perturbGraph_refines_schulzeOrder`, `perturbGraph_isTopHeavy` |
| Example 2 (`main.tex:361-401`, Fig. 2, Table 2) | `example2Weight`, `example2Graph`, `example2Graph_realizable`, `example2_beatpaths`, `example2_schulzeOrder`, `example2_induced_ABC_reverses_AB`, `example2_induced_AB_reverses_AB` |
| Example 3 (`main.tex:416-425`) | `example3Weight`, `example3Weight_antisymm`, `example3Weight_distinct`, `example3_schulzeOrder_eq`, `example3_card_two_reverses` (see Formalization Notes) |
| Theorem 4 (`main.tex:409-411`) | `schulzeOrder_realizes_bounded_strictPartialOrder` |
| Non-degenerate joint-hypothesis witnesses | `witness_example2_main_hypotheses`, `witness_diamond_theorem4` |

## Upstream Libraries Reused

- **Mathlib**: `extend_partialOrder` (`Mathlib.Order.Extension.Linear`), `harmonic`, `log_add_one_le_harmonic`, `harmonic_le_one_add_log` (`Mathlib.NumberTheory.Harmonic.{Defs,Bounds}`), `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.{Defs,Lemmas}`), `Fintype.orderIsoFinOfCardEq` (`Mathlib.Data.Finset.Sort`).
- **CSLib (`Cslib`)**: `Cslib.Probability.PMF.uniformOfFinset` (`Cslib.Probability.PMF`).
- **CSLib Frontier (`CslibFrontier`)**: `Cslib.GameTheory.SocialChoice.{Ranking,Profile,IsCondorcetWinner}` (`CslibFrontier.GameTheory.SocialChoice.{Ranking,Condorcet}`), `Cslib.Probability.PMF.pi` (`CslibFrontier.Probability.Product`), `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log` and `pi_sum_ge_one_add_mul_of_le_one` (`CslibFrontier.Probability.Chernoff`).

## Formalization Notes

1. **Parity condition for McGarvey realizability by total-order ballots (`main.tex:93`, `arXiv:2411.18790`):**
   In the prose discussion at `main.tex:93`, the paper remarks that by McGarvey's theorem every complete directed graph with antisymmetric integer edge weights can be realized as a weighted majority graph $G_{M,N,P}$ even if voter preferences are required to be total orders. Because every total-order preference profile over $n = |N|$ voters satisfies $w(x, y) \equiv n \pmod 2$ for all distinct $x, y \in M$ (`even_sub_card_majorityWeight_ranking`), an antisymmetric integer weight matrix containing both an even and an odd off-diagonal weight cannot be realized verbatim by total-order ballots; this is witnessed on three candidates by `Papers.arxiv_2411_18790.not_all_antisymm_realizable_by_rankings`. Three sharp positive statements are formalized in `Schulze.lean`:
   - Every antisymmetric integer weight matrix is realized verbatim by a profile of strict partial orders (`exists_strictOrderProfile_majorityWeight`), matching the paper's formal definition at `main.tex:89`.
   - Under total-order ballots, an antisymmetric integer weight matrix is realized verbatim if and only if all off-diagonal weights share the same parity (`exists_rankingProfile_majorityWeight_iff`).
   - Doubling every edge weight yields uniform even parity without changing any beatpath comparison, so every antisymmetric integer weight matrix has its exact Schulze order realized by a total-order profile (`exists_rankingProfile_schulzeOrder_eq`).

2. **Two-candidate boundary case in Example 3 (`main.tex:416-425`, `arXiv:2411.18790`):**
   Inside the proof of Theorem 4 (`main.tex:409-411`), Example 3 constructs edge weights in four disjoint positive pools (`tiny < small < medium < large`), assigning `(b, t)` a positive `small` weight and `(t, b)` its negation while relying on paths `t → z → b` through intermediate candidates $z \notin \{t, b\}$ to ensure $B(t, b) \ge \text{large} > \text{small} = B(b, t)$. When $|M| \ge 3$ such an intermediate candidate exists and Example 3 reproduces the target strict partial order exactly (`example3_schulzeOrder_eq`). When $|M| = 2$, no intermediate candidate exists, so literally assigning positive `small` weight to `(b, t)` yields $B(b, t) > B(t, b)$ and reverses $b < t$, as witnessed by `Papers.arxiv_2411_18790.example3_card_two_reverses`. Theorem 4 itself holds unconditionally for all finite candidate sets $M$ and is proved in full generality in `schulzeOrder_realizes_bounded_strictPartialOrder` (handling $|M| = 1$ with 0 voters, $|M| = 2$ with a single voter ranking $t > b$, and $|M| \ge 3$ via Example 3 and weight doubling).

3. **Minor typographical conventions:**
   At `main.tex:62` transitivity of a strict partial order is written with $\le$ where $<$ is intended; at `main.tex:187` step 4 of Algorithm 4 refers to partitioning $S$ where the full candidate set $M$ is meant (as clarified in `main.tex:191, 200`); and at `main.tex:262-263` Theorem 2 prints $\log_2 n$ and $O(m^2 \log n)$ where the proof (`main.tex:270-279`) uses the number of candidates $m$. All formal statements follow the paper's intended mathematical meaning.
