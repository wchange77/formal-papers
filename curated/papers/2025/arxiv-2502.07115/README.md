# Online Scheduling for LLM Inference with KV Cache Constraints (`arXiv:2502.07115v1`)

Lean 4 formalization of Patrick Jaillet, Jiashuo Jiang, Konstantina Mellou, Marco Molinaro, Chara Podimata, and Zijie Zhou, *"Online Scheduling for LLM Inference with KV Cache Constraints"* ([arXiv:2502.07115v1](https://arxiv.org/abs/2502.07115), version `arXiv:2502.07115v1`).

## Source & Attribution

- **Title**: *Online Scheduling for LLM Inference with KV Cache Constraints*
- **Author(s)**: Patrick Jaillet, Jiashuo Jiang, Konstantina Mellou, Marco Molinaro, Chara Podimata, Zijie Zhou
- **Copyright**: Copyright © 2026 Patrick Jaillet, Jiashuo Jiang, Konstantina Mellou, Marco Molinaro, Chara Podimata, Zijie Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07115 (`arXiv:2502.07115v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview

This formalization covers all mathematical models, algorithms, intermediate claims, lemmas, propositions, and theorems in `arXiv:2502.07115v1` under standard Lean axioms:

1. **Discrete KV-Cache Scheduling Model (`sec:model`) & Hindsight Optimal Integer Program (`sec:HO`)**:
   - Models prompt requests `KVRequest` (arrival time `a_i`, prompt size `s_i`, output length `o_i`), quadratic KV-cache memory-time volume `memVolume s o = s * o + o * (o + 1) / 2`, non-preemptive schedules `KVSchedule`, active memory usage `KVSchedule.memUsageAt`, schedule feasibility `IsFeasibleSchedule`, and hindsight optimal total end-to-end latency `optLatency`.
   - Formulates the binary Integer Program (`hoIPObjective`, `IsHOIPFeasible`) using `Optimization.IsBinary` (`PaperLib.Optimization.BigM.IntervalIndicator`) and proves exact correspondence with feasible schedules (`IsFeasibleSchedule.to_isHOIPFeasible`, `IsHOIPFeasible.to_schedule`).

2. **Deterministic Online Adversarial Lower Bound (`thm:advr`)**:
   - Defines deterministic non-anticipative online schedulers (`DeterministicOnlineAlg`) and proves `exists_adversarial_instance_competitive_ratio_ge`: for every deterministic online algorithm and every `k ≥ 2`, there is a valid instance with `M = 4 * k ^ 2` and `n = 2 * k ^ 2 + 1` requests whose competitive ratio is at least `√M / 28 = √(2 * (n - 1)) / 28 = Ω(√n)`.

3. **Memory-Constrained Shortest-First (`MC-SF`, `alg:1`), `MC-Benchmark` (`alg:2`), and Per-Round Complexity (`thm:complexity`)**:
   - Formalizes predicted memory usage `predMemStep` and ongoing active set `ongoingSet` (clearing completed requests once `t ≥ p_i + o_i`), proves the exact completion-time check equivalence `predMemStep_le_iff_completion` (`alg:1`, line 66), defines greedy longest feasible prefix selection (`mcsfSelectBatch`, `mcsfSelectBatch_eq_longest_feasible_prefix`), and proves feasibility of both `MC-SF` (`mcsfSchedule_isFeasibleSchedule`) and arrival-ordered `MC-Benchmark` (`mcBenchmarkSchedule_isFeasibleSchedule`).
   - Proves `mcsf_round_active_card_le` (`|S^{(t)} ∪ U| ≤ M`) and `mcsf_round_complexity_bound` (`thm:complexity`): `MC-SF` tests at most `M + 1` candidate requests and performs at most `(M + 1) ^ 2` completion-time checks per round (`O(M^2)` independent of `n`).
   - Formalizes the two-prompt concurrency illustration (`two_prompt_concurrent_feasible`, `subsec:diff`).

4. **Finish-Time LP Relaxation & Hindsight Optimal Lower Bounds (`claim:tStar`, `lemma:LBOPT`, `lemma:LBOPT2`)**:
   - Formulates the finish-time LP relaxation (`IsFinishLPFeasible`, `finishLPObjective`, `IsFinishLPOptimal`) and connects it to canonical inequality-form LP duality (`PaperLib.Optimization.LinearProgramming.StrongDuality`) via `isFinishLPFeasible_iff_isIneqPrimalFeasible` and `isFinishLPOptimal_iff_isIneqPrimalOptimal`.
   - Proves existence of an inversion-free LP optimum, derives `claim_tStar` (`claim:tStar`), and proves the hindsight optimal latency lower bounds `optLatency_lower_bound_robust` (`lemma:LBOPT2`) and `optLatency_lower_bound_exact` (`lemma:LBOPT`).

5. **Dyadic Bucket Upper Bounds (`claim:vol-around`, `claim:vol-around2`, `lemma:UBo`, `lemma:UBo2`, `lemma:UBAlg`, `lemma:UBAlg2`) & Main Competitive Ratio (`thm:main`)**:
   - Partitions requests into dyadic predicted-output buckets `predBucket predOut ℓ`, proves the three-interval peak-to-volume bounds `claim_vol_around_robust` (`claim:vol-around2`) and `claim_vol_around_exact` (`claim:vol-around`), derives the active span bounds `mcsf_bucket_span_bound_robust` / `mcsf_bucket_span_bound_robust_cube` (`lemma:UBo2`) and `mcsf_bucket_span_bound_exact` (`lemma:UBo`), and proves the total latency upper bounds `mcsf_totalLatency_upper_bound_robust` (`lemma:UBAlg2`) and `mcsf_totalLatency_upper_bound_exact` (`lemma:UBAlg`).
   - Combines upper and lower bounds to prove `mcsf_competitive_robust` (`thm:main`: `TEL ≤ 9216 * α ^ 5 * OPT` when `o_i ≤ predOut i ≤ α * o_i` and `2 * (s + predOut i) ≤ M`) and `mcsf_competitive_exact` (`TEL ≤ 9216 * OPT` when `α = 1`), plus unconditional non-degenerate joint-hypothesis witnesses `mcsf_competitive_joint_witness` (exercising multi-round `S^{(t)} ≠ ∅` and completion clearing at `p_i + o_i < p_i + predOut i`), `mcsf_completion_clearing_witness`, and `adversarial_lower_bound_joint_witness`.

## Modules

| Module | Contents | Source TeX |
| --- | --- | --- |
| [`Papers.arxiv_2502_07115`](Papers/arxiv_2502_07115/) | Root umbrella module re-exporting all formalization modules | `Main.tex` |
| [`Papers.arxiv_2502_07115.Defs`](Papers/arxiv_2502_07115/Defs.lean) | Discrete KV-cache model, memory volume, schedule feasibility, hindsight IP | `model.tex`, `HO.tex` |
| [`Papers.arxiv_2502_07115.OnlineAlgorithms`](Papers/arxiv_2502_07115/OnlineAlgorithms.lean) | `MC-SF` (`alg:1`), `MC-Benchmark` (`alg:2`), completion-time equivalence, feasibility | `Stochastic2.tex`, `Append4.tex` |
| [`Papers.arxiv_2502_07115.LowerBoundAndComplexity`](Papers/arxiv_2502_07115/LowerBoundAndComplexity.lean) | `O(M^2)` round complexity (`thm:complexity`), `Ω(√n)` lower bound (`thm:advr`), concurrency example | `Stochastic2.tex`, `Append1.tex`, `Preliminary.tex` |
| [`Papers.arxiv_2502_07115.LPLowerBound`](Papers/arxiv_2502_07115/LPLowerBound.lean) | Finish-time LP relaxation, `claim:tStar`, hindsight latency lower bounds (`lemma:LBOPT`, `lemma:LBOPT2`) | `Stochastic2.tex`, `robustUBApp.tex` |
| [`Papers.arxiv_2502_07115.AlgUpperBound`](Papers/arxiv_2502_07115/AlgUpperBound.lean) | Dyadic buckets, `claim:vol-around`/`2`, `lemma:UBo`/`2`, `lemma:UBAlg`/`2` | `Stochastic2.tex`, `robustUBApp.tex` |
| [`Papers.arxiv_2502_07115.MainCompetitive`](Papers/arxiv_2502_07115/MainCompetitive.lean) | Main competitive ratio theorems (`thm:main`) and joint-hypothesis witnesses | `Stochastic2.tex`, `robustUBApp.tex` |

## Source Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| KV-cache model & latency | `model.tex:1-20` | `KVRequest`, `memVolume`, `KVSchedule`, `KVSchedule.totalLatency`, `IsFeasibleSchedule`, `optLatency` |
| Hindsight Optimal IP (`eq:objective`–`eq:integrality`) | `HO.tex:8-13` | `hoIPObjective`, `IsHOIPFeasible`, `IsFeasibleSchedule.to_isHOIPFeasible`, `IsHOIPFeasible.to_schedule` |
| Theorem `thm:advr` (`Ω(√n)` lower bound) | `Stochastic2.tex:9-12`, `Append1.tex:9-32` | `DeterministicOnlineAlg`, `exists_adversarial_instance_competitive_ratio_ge` |
| Algorithm 1 (`MC-SF`, `eqn:Constraint`, `eqn:Selection`) | `Stochastic2.tex:22-79` | `predMemStep`, `predMemStep_le_iff_completion`, `mcsfSelectBatch`, `mcsfSchedule`, `mcsfSchedule_isFeasibleSchedule` |
| Proposition `thm:complexity` (`O(M^2)` complexity) | `Stochastic2.tex:83-85`, `Append1.tex:38-42` | `mcsf_round_active_card_le`, `mcsf_round_complexity_bound` |
| Claim `claim:vol-around` / `claim:vol-around2` | `Stochastic2.tex:129-135`, `robustUBApp.tex:20-26` | `claim_vol_around_exact`, `claim_vol_around_robust` |
| Lemma `lemma:UBo` / `lemma:UBo2` | `Stochastic2.tex:121-153`, `robustUBApp.tex:12-50` | `mcsf_bucket_span_bound_exact`, `mcsf_bucket_span_bound_robust`, `mcsf_bucket_span_bound_robust_cube` |
| Lemma `lemma:UBAlg` / `lemma:UBAlg2` | `Stochastic2.tex:110-195`, `robustUBApp.tex:54-98` | `mcsf_totalLatency_upper_bound_exact`, `mcsf_totalLatency_upper_bound_robust` |
| Claim `claim:tStar` | `Stochastic2.tex:229-240`, `robustUBApp.tex:130-141` | `claim_tStar`, `claim_tStar_top` |
| Lemma `lemma:LBOPT` / `lemma:LBOPT2` | `Stochastic2.tex:201-268`, `robustUBApp.tex:106-169` | `optLatency_lower_bound_exact`, `optLatency_lower_bound_robust` |
| Theorem `thm:main` (`O(1)` competitive ratio) | `Stochastic2.tex:90-92`, `robustUBApp.tex:174` | `mcsf_competitive_robust`, `mcsf_competitive_exact` |
| Algorithm 2 (`MC-Benchmark`) | `Append4.tex:11-38` | `mcBenchmarkSchedule`, `mcBenchmarkSchedule_isFeasibleSchedule` |
| Two-prompt concurrency example | `Preliminary.tex:40` | `two_prompt_concurrent_feasible` |

## Build & Verification

Build the full formalization from the repository root with:

```bash
lake build
```
