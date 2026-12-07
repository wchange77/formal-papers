# Latency Guarantees for Caching with Delayed Hits (`arXiv:2501.16535`)

Lean 4 (`v4.36.0`) formalization of the finite-state machine model and competitive-ratio analysis from Keerthana Gurushankar, Noah G. Singer, and Bernardo Subercaseaux, *Latency Guarantees for Caching with Delayed Hits* (`arXiv:2501.16535`).

All theoretical definitions, propositions, lemmas, and the main competitive-ratio theorem (Sections 1–3 of `main.tex`, including the extension to arbitrary marking algorithms) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 (empirical evaluation on benchmark traces and Gurobi simulations) and Section 5 (discussion and open questions) contain no theorems and are outside the formalization scope.

## Source & Attribution

- **Title**: *Latency Guarantees for Caching with Delayed Hits*
- **Author(s)**: Keerthana Gurushankar, Noah G. Singer, Bernardo Subercaseaux
- **Copyright**: Copyright © 2025 Keerthana Gurushankar, Noah G. Singer, Bernardo Subercaseaux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16535 (`arXiv:2501.16535`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2501_16535` and are re-exported by [Papers/arxiv_2501_16535.lean](Papers/arxiv_2501_16535/):

- [Model.lean](Papers/arxiv_2501_16535/Model.lean): Competitive ratio (`Section 1.1`), the delayed-hits finite-state machine (`ExecutionTrace`, `exec`), schedule validity (`ValidSchedule`), Propositions `prop:dhit-to-miss` and `prop:cache-size`, cache-size invariance `|S^(t)| = k`, recovery of classical demand paging (`Cslib.DataStructure.Paging`) at `Z = 1`, the bounded `Z`-step finite automaton (`HistoryWindow`, `windowStep`, `finite_historyWindow`), the `(Z, k)`-DelayedHitsCaching problem (`cost`, `optCost`), the optimal offline policy (`optPolicy`, `IsOptimalSchedule`), and the online LRU policy (`tLast`, `IsLRUSchedule`, `lruSchedule`, `lruPolicy`, `lruSchedule_online`).
- [Phases.lean](Papers/arxiv_2501_16535/Phases.lean): Half-open contiguous interval partitions (`TimeInterval`, `IsContiguousPartition`), the phase partition (`phases`, `phasePagesIn`, `IsFreshInPhase`; Section 3.1), the superphase partition (`superphases`, `superphasesOf`; Section 3.2), and ground verifications of Examples 3 and 4.
- [UpperBound.lean](Papers/arxiv_2501_16535/UpperBound.lean): Phase and superphase latencies (`phaseLatency`, `superphaseLatency`, `sum_superphaseLatency_eq_totalLatency`), marking schedules (`IsMarking`), proof that every LRU schedule is marking (`isMarking_of_isLRUSchedule`, `isMarking_lruSchedule`), cache residency after arrival time (`arrivalTime`, `mem_cache_of_marking_ge_arrivalTime`), and the phase and superphase upper bounds (`lem:plru-ub:phase`, `lem:plru-ub`; Section 3.4).
- [LowerBound.lean](Papers/arxiv_2501_16535/LowerBound.lean): Existence of a miss in every non-final superphase (`lem:popt-lb:phase`), the superphase lower bound (`lem:popt-lb`; Section 3.5), single-superphase base cases, Theorem `thm:lru-bound` (`L_LRU ≤ 8 k Z · L_OPT` and `CR(P_LRU) ≤ 8 k Z`, hence `O(k Z)`, proved for arbitrary valid marking policies and specialized to `P_LRU`; Section 3.3), and a concrete intended-domain witness (`witness_nondegenerate_instance`).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2501_16535`) | Notes |
| :--- | :--- | :--- |
| Definition (Competitive ratio, `L200-209`) | `instanceCompetitiveRatio`, `competitiveRatio`, `competitiveRatioUniform` | `ℝ≥0∞`-valued ratio and `limsup_{T → ∞} sup_{|r|=T}` |
| FSM model & validity (`L262-294`) | `RequestStatus`, `ExecutionTrace`, `exec`, `ValidSchedule` | 0-indexed steps `Fin T`, pages `Fin n`, `initCache k n` |
| Proposition `prop:dhit-to-miss` (`L298-306`) | `prop_dhit_to_miss`, `delayedHit_unique_miss`, `exec_latency_of_delayedHit` | Unique associated miss in `{1, ..., Z - 1}` and latency `Z - i` |
| Proposition `prop:cache-size` & corollary (`L309-317`) | `prop_cache_size`, `card_cache_eq`, `validCache_of_validSchedule` | `r_{t-Z} ∉ S^(t-1)` and `\|S^(t)\| = k` |
| `Z = 1` classical caching & finite automaton (`L322-332`) | `status_ne_delayedHit_of_delay_one`, `stepLatency_eq_paging_stepCost_of_delay_one`, `validStep_of_delay_one_no_bypass`, `HistoryWindow`, `windowStep_exec`, `finite_historyWindow` | Bridges to `Cslib.DataStructure.Paging`; `Z`-step window state |
| Definition `def:dhits` (`L339-341`) | `totalLatency`, `cost`, `optCost`, `optCost_eq_iInf_cost` | `cost ∈ ENat` (`⊤` on invalid schedules) |
| Definition (Optimal policy, `L345-347`) | `IsOptimalSchedule`, `optPolicy`, `isOptimalSchedule_optPolicy`, `cost_optPolicy` | Valid schedule minimizing latency |
| Definition (LRU policy, `L349-357`) | `tLast`, `IsLRUSchedule`, `lruSchedule`, `lruPolicy`, `isLRUSchedule_lruSchedule`, `lruSchedule_online` | Any tie-breaking (`IsLRUSchedule`) + canonical online `lruSchedule` |
| Phases & Example 3 (`L379-392`) | `phases`, `phases_isContiguousPartition`, `card_phasePages_le`, `card_phasePages_eq_of_lt_last`, `IsFreshInPhase`, `first_request_fresh`, `example3_phases` | Exact partition of `[0, T)` |
| Superphases & Example 4 (`L396-412`) | `superphases`, `superphasesOf`, `superphasesOf_isContiguousPartition`, `superphasesOf_sum_min_le`, `superphasesOf_prefix_length_ge`, `example4_superphases` | Depends only on phase lengths and `Z` |
| Lemma (`e_LRU` is marking, `L468-476`) | `IsMarking`, `isMarking_of_isLRUSchedule`, `isMarking_lruSchedule` | Holds for every LRU tie-breaking |
| Lemma (Cache residency after `t_2`, `L478-494`) | `arrivalTime`, `mem_cache_of_marking_ge_arrivalTime` | Holds for every valid marking schedule |
| Lemma `lem:plru-ub:phase` (`L447-451`) | `phaseLatency_le_of_marking`, `phaseLatency_le_lru` | `≤ k Z min(Z, \|P^i\|)` |
| Lemma `lem:plru-ub` (`L427-429`) | `superphaseLatency_le_of_marking`, `superphaseLatency_le_lru` | `≤ 4 k Z^2` |
| Lemma `lem:popt-lb:phase` (`L509-539`) | `exists_miss_in_superphase` | Holds for every valid schedule |
| Lemma `lem:popt-lb` (`L431-433`) | `superphaseLatency_ge_of_valid`, `superphaseLatency_ge_opt` | `≥ Z` for every `j < m - 1` |
| Theorem `thm:lru-bound` (`L370-372`, `L437-439`) | `totalLatency_le_eight_mul_optCost_of_marking`, `lru_totalLatency_le_eight_mul_optCost`, `lru_instanceCompetitiveRatio_le`, `lru_real_ratio_le`, `marking_competitiveRatio_le`, `lru_competitiveRatio_le`, `lru_competitiveRatioUniform_le`, `thm_lru_bound_bigO` | Explicit constant `8 k Z`, generalized to all valid marking policies |

## Conventions & Scope Notes

- **Standing parameter bounds:** The paper models cache size `k ≥ 1`, page universe `[n]` containing the initial cache `[k]` (`k ≤ n`), and fetch delay `Z ≥ 1` (Section 2). All main theorems carry these explicit hypotheses (`1 ≤ Z`, `1 ≤ k`, `k ≤ n`).
- **0-indexed steps and pages:** Time steps `1, ..., T` and pages `1, ..., n` are represented by `Fin T` and `Fin n`, with initial cache `initCache k n = {p : Fin n | p.val < k}`.
- **Bounded-window automaton:** In Section 2.2 (`main.tex:324-332`), `HistoryWindow Z n` stores the cache together with the `Z` preceding statuses and request pages (`t - 1, ..., t - Z`) needed to evaluate the eviction test on `σ^(t - Z)` and `r_{t - Z}` as well as the delayed-hit check over `1 ≤ i < Z`.
- **Upstream reuse:** The `Z = 1` reduction and cache-size invariant connect directly to `Cslib.DataStructure.Paging.{ValidCache, ValidStep, stepCost}` from `CslibFrontier.DataStructure.Paging.Basic`.
