# Fixed Order Scheduling with Deadlines (`arXiv:2412.10760`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Andre Berger, Arman Rouhani, and Marc Schröder, *Fixed Order Scheduling with Deadlines* (`arXiv:2412.10760`). Every compiled definition, lemma, claim, theorem, example, and remark in `main.tex` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or megatheorems.

## Source & Attribution

- **Title**: *Fixed Order Scheduling with Deadlines*
- **Author(s)**: Andre Berger, Arman Rouhani, Marc Schröder
- **Copyright**: Copyright © 2024 Andre Berger, Arman Rouhani, Marc Schröder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10760 (`arXiv:2412.10760`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Problem Model

An instance `I : Papers.arxiv_2412_10760.Instance n` specifies `n` jobs ordered by priority `0 < 1 < … < n - 1`, with positive integer processing times `I.p : Fin n → ℕ` and deadlines `I.d : Fin n → ℕ` satisfying `0 < I.p j ≤ I.d j`, and slacks `I.slack j = I.d j - I.p j`. A schedule `τ : Fin n → α` assigns each job to a machine; jobs on the same machine run in the fixed priority order without idle time, so job `j` completes at `completionTime I τ j = ∑ k ≤ j with τ k = τ j, I.p k`. A schedule is feasible (`IsFeasibleSchedule I τ`) when `completionTime I τ j ≤ I.d j` for all `j`. The objective `opt I` is the minimum number of open machines (`openMachineCount τ`) over all feasible schedules.

The formalization models both greedy algorithms studied in the paper:

- **First-Fit (`ffSchedule`, `ffCount`)**: assigns each job in priority order to the smallest-indexed machine on which it finishes within its deadline.
- **Next-Fit (`nfSchedule`, `nfCount`)**: assigns each job in priority order to the most recently opened machine if it fits, and otherwise opens the next machine.
- **DP-Driven Greedy Set Cover (`dpGreedySets`, `dpGreedySchedule`, `dpGreedyCount`, `dpGreedySteps`)**: iteratively solves an `O(n²)` dynamic program `dpMinCompletion` (`D(i, k)`) to select a maximum-cardinality single-machine-feasible subset of unscheduled jobs.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2412_10760.lean` | Root module re-exporting all six submodules |
| `Papers/arxiv_2412_10760/Defs.lean` | `Instance`, loads, `IsFeasibleSchedule`, `opt`, First-Fit, and Next-Fit API |
| `Papers/arxiv_2412_10760/NextFitUnbounded.lean` | Fibonacci family `instance1` and Lemma 1 (unbounded Next-Fit ratio) |
| `Papers/arxiv_2412_10760/UnitProcessing.lean` | Section 3.1: Claims 1–2 and Theorem 1 (First-Fit optimality for `p_j = 1`) |
| `Papers/arxiv_2412_10760/MonotoneOrders.lean` | Sections 3.2–3.3 & Appendices A.1–A.2: Lemma 2, Claims 3–6, Example 1, Remark, Theorems 2–4 |
| `Papers/arxiv_2412_10760/LimitedMachines.lean` | Section 3.3 & Appendix A.3: Lemma 3, Theorem 5 (`OPT ≤ 2`), Theorem 6 (`OPT ≤ 3`) |
| `Papers/arxiv_2412_10760/LogApprox.lean` | Section 3.4: DP `D(i, k)`, Greedy Set Cover bridge, and Theorem 7 (`O(log n)`-approx) |

## Source-to-Lean Result Mapping

All declarations live under `namespace Papers.arxiv_2412_10760`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| **Instance 1 & Lemma 1** (`main.tex:225–236`) | `instance1`, `nfSchedule_instance1`, `nfCount_instance1`, `opt_instance1`, `nf_ratio_instance1`, `nextFit_unbounded_ratio` |
| **Claim 1** (`\label{lm:sorted-loads}`, `main.tex:250–255`) | `ff_unit_loads_antitone`, `ff_unit_prefixLoad_antitone` |
| **Claim 2** (`main.tex:260–262`) | `exists_optimal_agree_prefix_unit` |
| **Theorem 1** (`main.tex:241–243`) | `ff_optimal_unit`, `ffSteps_le_triangular`, `ffSteps_le_sq`, `ff_solves_unit_optimally` |
| **Lemma 2** (`\label{lm:FF=NF}`, `main.tex:328–330`) | `nfSchedule_eq_ffSchedule_of_antitone_slack`, `nfCount_eq_ffCount_of_antitone_slack` |
| **Claim 3** (`\label{lm:ub1}`, `main.tex:356–361`) | `claim_ub1` |
| **Claim 4** (`\label{lm:ub2}`, `main.tex:369–375`) | `claim_ub2` |
| **Theorem 2** (`\label{th:NF=2}`, `main.tex:340–342`) | `ffCount_lt_two_mul_opt_of_antitone_slack`, `ffCount_le_two_mul_opt_of_antitone_slack`, `nfCount_le_two_mul_opt_of_antitone_slack`, `example1_tight_antitone_slack` |
| **Example 1** (`\label{ex1}`, `main.tex:401–405`) | `example1`, `example1_slack`, `example1_antitone_slack`, `ffSchedule_example1`, `ffCount_example1`, `opt_example1`, `example1_ratio`, `example1_tight_two` |
| **Claim 5** (`\label{lm:ub2-NDS}`, `main.tex:590–596`) | `claim_ub2_nds` |
| **Remark** (`main.tex:626–628`, ref `ex1`) | `example1_slack`, `example1_monotone_slack`, `example1_tight_monotone_slack` |
| **Theorem 3** (`\label{th:FF=2-NDS}`, `main.tex:410–412, 576–578`) | `ffCount_lt_two_mul_opt_of_monotone_slack`, `ffCount_le_two_mul_opt_of_monotone_slack`, `example1_tight_monotone_slack` |
| **Claim 6** (`main.tex:660–666`) | `claim_ub2_nid` |
| **Theorem 4** (`\label{th:FF=2-NID}`, `main.tex:414–416, 633–635`) | `ffCount_lt_two_mul_opt_of_antitone_d`, `ffCount_le_two_mul_opt_of_antitone_d` |
| **Lemma 3** (`\label{lm:24}`, `main.tex:726–728`) | `lemma_24` (contradiction-step lemma proved directly prior to Theorem 5) |
| **Theorem 5** (`\label{th:FF=2-4}`, `main.tex:418–420, 705–707`) | `ffCount_le_three_of_opt_le_two`, `ffCount_three_halves_approx_of_opt_le_two` |
| **Theorem 6** (`\label{th:FF=last}`, `main.tex:422–424, 783–785`) | `ffCount_le_six_of_opt_le_three`, `ffCount_two_approx_of_opt_le_three`, `ff_ratio_le_two_of_opt_le_three` |
| **Theorem 7** (`\label{th:lognApprox}`, `main.tex:430–461`) | `dpMinCompletion`, `dpMinCompletion_le_sum`, `dpSubset_spec`, `dpGreedySchedule_isFeasible`, `dpGreedySteps_le`, `greedy_eq_dpGreedySets`, `dpGreedyCount_le_harmonic_mul_opt`, `dpGreedyCount_le_one_add_log_mul_opt`, `dpGreedy_log_approx`, `dpGreedy_O_log_approx` |

Non-degenerate intended-domain witnesses (`n ≥ 3`, `OPT ≥ 2`) are included for every hypothesis class: `instance1` (Next-Fit ratio), `exists_nontrivial_unit_instance` (Theorem 1), `example1` (Theorems 2, 3, 5, 6, 7), and `exists_nontrivial_antitone_d_instance` (Theorem 4).

## Upstream Reuse

Theorem 7 (`LogApprox.lean`) bridges the polynomial-time DP-driven greedy set-cover algorithm directly to `CslibFrontier`:

- `CslibFrontier.Algorithms.Lean.SetCover.Greedy`: `Cslib.Algorithms.Lean.SetCover.greedy`, `Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_card_mul`, and `Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul`.
- `CslibFrontier.Foundations.NumberTheory.Harmonic`: `harmonic_nonneg`.
