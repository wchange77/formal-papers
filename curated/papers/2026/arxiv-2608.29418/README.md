# Scheduling to Maximize Weighted Throughput with an Active-Time Budget (`arXiv:2608.29418`)

Lean 4 formalization of *Scheduling to Maximize Weighted Throughput with an Active-Time Budget* by
Susanne Albers and G. Wessel van der Heijden (`arXiv:2608.29418`).

All definitions, intermediate structural lemmas, polynomial-time / parameterized algorithms,
NP-hardness reductions, and concrete non-degenerate witnesses live under
`namespace Papers.arxiv_2608_29418` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Scheduling to Maximize Weighted Throughput with an Active-Time Budget*
- **Author(s)**: Susanne Albers, G. Wessel van der Heijden
- **Copyright**: Copyright © 2026 Susanne Albers, G. Wessel van der Heijden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29418 (`arXiv:2608.29418`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical definitions and complexity-theoretic foundations
from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`Cslib.Complexity`**: `P`, `NP`, `NPHard`, `XP`, `FPT`, `ThreeSAT_npHard`,
  `IndependentSet_npHard`, `OptProblem`, `HasFPTAS`, and `no_fptas_of_pseudoPoly_npHard`.
- **`Cslib.Algorithms.Lean.Scheduling.Precedence`**: `IsFeasible`, `running`, and `makespan` for
  the Appendix A parallel-machine precedence scheduling problem `P | ioc, p_j = 1 | C_max`.
- **`Cslib.Logic.PL`**: `CNF`, `Clause`, `Literal`, `Clause.eval`, `CNF.eval`, and `CNF.compact`.
- **`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity`**:
  `Turing.MultiTapeTM.ComputableInPolyTime`, binary/unary encodings (`encNat`, `encUnary`,
  `encIntBin`, `encList`, `encPair`, `encBool`), and polynomial-time closure combinators.
- **`TauCeti.Data.Finset.Laminar`**: `Finset.NestedOrDisjoint` for laminar interval families.

## Main Results

Every compiled definition, lemma, and theorem in `main.tex` is
formalized 1-to-1 inside `namespace Papers.arxiv_2608_29418`:

| Source (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1 (Problem model) | `Job`, `Job.window`, `Schedule`, `Schedule.IsFeasible`, `optThroughput`, `unboundedOptThroughput`, `ActiveTimeDecision`, `UnboundedActiveTimeDecision` | `Defs`, `UnboundedHardness` |
| Theorem 1 (`main.tex:194`) | `unboundedActiveTime_npHard_unaryK`, `unboundedActiveTime_npHard`, `activeTime_npHard_unaryK`, `activeTime_npHard`, `unboundedActiveTime_no_fptas_unless_P_eq_NP`, `dagMaxDiCut_npHard`, `knapsack_disjoint_equiv` | `DagMaxDiCut`, `UnboundedHardness` |
| Lemma 1 (`lem:canonical_time_slots`, `main.tex:255`) | `canonicalSlots`, `card_canonicalSlots_le`, `exists_activeSet_subset_canonicalSlots`, `exists_schedule_subset_canonicalSlots` | `CanonicalSlots` |
| Lemma 2 (`lem:general_unbounded_schedule_jobs`, `main.tex:293`) | `block`, `card_block`, `card_block_inter_window_ge` | `UnboundedBuckets` |
| Lemma 3 (`main.tex:311`) | `greedyBucketActiveSet`, `greedyBucket_card_le`, `greedyBucket_weight_ge` | `UnboundedBuckets` |
| Lemma 4 (`lem:general_unbounded_large_contiguous`, `main.tex:345`) | `exists_contiguousBlock_of_large_feasible`, `largeBucketActiveSet`, `largeBucket_weight_ge` | `UnboundedApprox` |
| Theorem 2 (`main.tex:372`) | `unboundedApproxAlg`, `unboundedApproxAlg_feasible`, `unboundedApproxAlg_approx`, `unboundedApproxAlg_approx_logb`, `computableInPolyTime_unboundedApproxAlg` | `UnboundedApprox` |
| Definition 1 (`def:proper_inversion_pair`, `main.tex:402`) | `IsProperFamily`, `IsProperOrder`, `IsInversionPair`, `IsCanonical` | `ProperIntervals` |
| Lemma 5 (`lem:proper_exchange`, `main.tex:407`) | `exists_canonical_schedule_eq`, `exists_optimal_canonical_schedule` | `ProperIntervals` |
| Lemma 6 (`lem:proper_canonical_monotonicity`, `main.tex:423`) | `canonical_monotonicity` | `ProperIntervals` |
| Lemma 7 (`lem:proper_few_splits`, `main.tex:437`) | `IsSplitAt`, `splitJobs`, `card_splitJobs_le` | `ProperIntervals` |
| Lemma 8 (`lem:proper_consecutive_fully_scheduled`, `main.tex:500`) | `liveJobs`, `exists_cut_index_nonSplit`, `canonicalCut`, `canonicalCut_mono` | `ProperIntervals` |
| Theorem 3 (`thm:proper_weighted_throughput_xp`, `main.tex:577`) | `properDP`, `properDP_eq_optThroughput`, `card_properDPTablePrefix_le`, `ProperActiveTimeDecision`, `properActiveTime_mem_XP` | `ProperDP`, `ProperDPCorrect`, `ProperXP` |
| Theorem 4 (`main.tex:692`) | `IsLaminarFamily`, `laminarDP`, `laminarDP_eq_optThroughput`, `length_capProfiles`, `LaminarActiveTimeDecision`, `laminarActiveTime_mem_FPT` | `LaminarIntervals`, `LaminarSound`, `LaminarCorrect`, `LaminarCapped`, `LaminarFPTSub`, `LaminarFPT` |
| Definition 2 (`main.tex:780`) | `BalancedSATInstance`, `BalancedSAT`, `threeSATToBalancedSAT`, `balancedSAT_npHard` | `BalancedSAT` |
| Definitions 3–5 (`main.tex:821, 835, 859`) | `IOCChain`, `IOCInstance`, `iocPrec`, `IOCDecision`, `xChains`, `yChains`, `zChainsForVar`, `zChains`, `balancedSATToIOC` | `IOCDefs` |
| Lemma 9 (`lem:NP_critical_path`, `main.tex:881`) | `ioc_critical_path` | `IOCDefs` |
| Lemma 10 (`lem:NP_choice_precedence_constraints`, `main.tex:903`) | `ioc_choice_precedence_constraints` | `IOCDefs` |
| Lemma 11 (`lem:np_balancedSAT_to_schedule`, `main.tex:927`) | `ioc_balancedSAT_to_schedule` | `IOCForward` |
| Lemma 12 (`lem:np_schedule_to_balancedSAT`, `main.tex:957`) | `ioc_schedule_to_balancedSAT`, `balancedSATToIOC_mem_iff` | `IntervalOrderedChains` |
| Appendix A Main Theorem (`main.tex:759–1005`) | `computableInPolyTime_balancedSATToIOC`, `ioc_npHard` | `IOCHardness` |
| Non-degenerate YES witnesses | `witnessUnboundedOpt_spec`, `witnessUnbounded_and_bounded_mem`, `witnessDag_mem`, `witnessProperDecision_mem`, `witnessLaminarDecision_mem`, `witnessBalancedSAT_and_IOC_mem` | `Witnesses` |

## Modules

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2608_29418.lean` | Root umbrella re-exporting all 22 submodules |
| `Papers/arxiv_2608_29418/Defs.lean` | Core job, schedule, throughput, instance, and polynomial-time encoding definitions |
| `Papers/arxiv_2608_29418/CanonicalSlots.lean` | Canonical slot set `canonicalSlots` and Lemma 1 (`lem:canonical_time_slots`) |
| `Papers/arxiv_2608_29418/DagMaxDiCut.lean` | NP-hardness of cardinality `MaxDiCut` on simple topologically-ordered DAGs |
| `Papers/arxiv_2608_29418/UnboundedHardness.lean` | Theorem 1: strong NP-hardness (unary/binary `K`, bounded/unbounded `m`) and no-FPTAS unless `P = NP` |
| `Papers/arxiv_2608_29418/UnboundedBuckets.lean` | Power-of-two processing-time bucketing, Lemmas 2–3, and polynomial-time bucket subroutines |
| `Papers/arxiv_2608_29418/UnboundedApprox.lean` | Lemma 4 and Theorem 2: polynomial-time `Ω(1 / log K)`-approximation algorithm |
| `Papers/arxiv_2608_29418/ProperIntervals.lean` | Proper interval families, Definition 1, and Lemmas 5–8 (`IsCanonical`, `splitJobs`, `canonicalCut`) |
| `Papers/arxiv_2608_29418/ProperDP.lean` | Dynamic program (`properDP`, `properDPCapped`) for proper intervals |
| `Papers/arxiv_2608_29418/ProperDPCorrect.lean` | Soundness and completeness (`properDP_eq_optThroughput`) of the proper-interval DP |
| `Papers/arxiv_2608_29418/ProperXP.lean` | State-space bound, polynomial-time table transitions, and Theorem 3 (`properActiveTime_mem_XP`) |
| `Papers/arxiv_2608_29418/LaminarIntervals.lean` | Laminar families (`Finset.NestedOrDisjoint`), bottom-up forest, stars-and-bars profiles, and `laminarDP` |
| `Papers/arxiv_2608_29418/LaminarSound.lean` | Schedule reconstruction and soundness (`laminarDP_le_optThroughput`) |
| `Papers/arxiv_2608_29418/LaminarCorrect.lean` | Completeness (`laminarDP_eq_optThroughput`) and profile-table cardinality bound |
| `Papers/arxiv_2608_29418/LaminarCapped.lean` | Capped laminar DP agreeing identically with `laminarDP` at the stars-and-bars cap |
| `Papers/arxiv_2608_29418/LaminarFPTSub.lean` | Polynomial-time subroutines for forest construction and capped profile-table transitions |
| `Papers/arxiv_2608_29418/LaminarFPT.lean` | Theorem 4: `FPT` membership (`laminarActiveTime_mem_FPT`) parameterized by `K + m` |
| `Papers/arxiv_2608_29418/BalancedSAT.lean` | Definition 2 (`BalancedSAT`) and polynomial-time reduction from `ThreeSAT` |
| `Papers/arxiv_2608_29418/IOCDefs.lean` | `IOCInstance`, `IOCDecision`, Definitions 3–5 (`X`, `Y`, `Z` gadgets), and Lemmas 9–10 |
| `Papers/arxiv_2608_29418/IOCForward.lean` | Chain-label uniqueness API and Lemma 11 (`ioc_balancedSAT_to_schedule`) |
| `Papers/arxiv_2608_29418/IntervalOrderedChains.lean` | Lemma 12 (`ioc_schedule_to_balancedSAT`) and reduction equivalence (`balancedSATToIOC_mem_iff`) |
| `Papers/arxiv_2608_29418/IOCHardness.lean` | Polynomial-time computability of `balancedSATToIOC` and Appendix A NP-hardness (`ioc_npHard`) |
| `Papers/arxiv_2608_29418/Witnesses.lean` | Concrete non-degenerate YES witnesses for Sections 2, 3, 4, and Appendix A (including the running example from `main.tex:808`) |

## Standing Conventions

- **Positive processing times and nonempty windows**: Following Section 1 (`main.tex:129–139`),
  each job has positive integer processing time `0 < p_j` and a nonempty discrete release–deadline
  window `r_j ≤ d_j` (represented by `Finset.Icc j.release j.deadline`). These standing hypotheses
  are carried explicitly in `unboundedApproxAlg_approx`, `ProperActiveTimeDecision`, and
  `LaminarActiveTimeDecision`.
- **Logarithmic approximation factor in Theorem 2**: Both the exact discrete bound using
  `Nat.clog 2 K + 1` (`unboundedApproxAlg_approx`) and the equivalent real-logarithm form
  `⌈Real.logb 2 K⌉₊ + 1` (`unboundedApproxAlg_approx_logb`) are proved with explicit constant
  `1 - Real.exp (-1 / 8)`.
- **Clause width in Appendix A intermediate lemmas**: The clause-filler count `m - n - n_i + 1`
  and slot-load bound `1 + n + n_i ≤ m` (`m = 2n + 2`, `main.tex:841, 950`) assume each clause has
  at most `n` literals (`c.length ≤ F.numVars`). This hypothesis is stated explicitly on Lemmas 11–12
  (`ioc_balancedSAT_to_schedule`, `ioc_schedule_to_balancedSAT`, `balancedSATToIOC_mem_iff`) and is
  discharged automatically by `threeSATToBalancedSAT_wellFormed` (`numVars ≥ 6`, `c.length ≤ 3`),
  so the headline theorem `ioc_npHard` is unconditional on `IOCDecision`.
