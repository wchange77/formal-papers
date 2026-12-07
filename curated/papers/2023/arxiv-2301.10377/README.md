# Online Variable-Weight Scheduling with Preempting on Jobs with Linear and Exponential Penalties

Lean 4 (`v4.36.0`) formalization of `arXiv:2301.10377` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Online variable-weight scheduling with preempting on jobs with linear and exponential penalties*
- **Author(s)**: Frederick Tang, Fareed Sheriff, Andrew Wang
- **Copyright**: Copyright © 2023 Frederick Tang, Fareed Sheriff, Andrew Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.10377 (`arXiv:2301.10377`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, scheduling policies, offline optimality theorems, lower bounds, competitive-ratio analyses, and repaired threshold/regime bounds from `main.tex` (`arXiv:2301.10377`). Every theorem is proved unconditionally under standard Lean axioms with zero `sorry`, `admit`, or `native_decide`.

### Modules

- `Papers/arxiv_2301_10377.lean`: root re-export module for `Papers.arxiv_2301_10377`.
- `Papers/arxiv_2301_10377/Defs.lean`: discrete-time single-machine preemptive scheduling framework (`LinearJob`, `ExpJob`, `Schedule`, `workDone`, `completionTime`, `expPotential`, `linTotalCost`, `expTotalCost`, `mixedTotalCost`), policy predicates (`IsHPF`, `IsHWF`, `IsNaive`, `IsThresholdAlg`, `IsExpFirstAlg`), and constructive existence of valid schedules for every finite instance (`greedySchedule`, `exists_valid_*`).
- `Papers/arxiv_2301_10377/NaiveAndSmith.lean`: Section 2.2 linear Smith's rule offline preemptive optimality and 2-approximation; Section 3.1 Naïve `Ω(M / s_min)` lower bound and exponential offline Smith's rule; Section 3.2 `L_OPT + E_OPT ≤ C_OPT` decomposition bound.
- `Papers/arxiv_2301_10377/PotentialLemma.lean`: Least-Laxity-First (`IsLLF`) equivalence with HPF, the Section 3.2 Case 1 **Potential Lemma**, and the coupled interleaving state-machine tail-count bound.
- `Papers/arxiv_2301_10377/ExpCompetitiveness.lean`: sharp `(2x - 1) / (x - 1)` competitive ratio for HPF across all `x > 1` and all tie-breakings, the identical-jobs cascading `x / (x - 1)` lower bound, and the group-swap inequality.
- `Papers/arxiv_2301_10377/CasesTwoThree.lean`: Section 3.2 Case 2 (`hwf_max_weight_le`, `hwf_lin_competitive`) and Case 3 pairwise and global exponential-linear bounds (plus the no-`+1` counterexample).
- `Papers/arxiv_2301_10377/MixedAlgorithms.lean`: Section 3.2 Case 4 and Algorithm 1 (literal threshold refutation and scale-invariant `θ = √(M * s_min)` repair achieving the paper's exact bound), Section 4 Algorithm 2 (`IsExpFirstAlg` general and `n * log_x(M * n / s_min)` regime bounds plus unguarded counterexample), and non-degenerate joint-hypothesis non-vacuity witnesses (`mixed_algorithms_nonvacuity_witness`).

## Formalized Results

All declarations reside in `namespace Papers.arxiv_2301_10377`.

| Paper reference (`main.tex`) | Statement | Lean declaration(s) |
| :--- | :--- | :--- |
| §2.2 (L373–385) | Linear Smith's rule exchange and offline preemptive optimality (`1 \|\| ∑ w_i C_i`) | `lin_offline_swap_iff`, `lin_offline_smith_optimal` |
| §2.2 (L387–389) | Preemptive Smith's rule 2-approximation (`1 \| r_j, pmtn \| ∑ w_j C_j`) | `lin_preemptive_smith_two_approx` |
| §3.1 (L434–441) | Naïve algorithm `Ω(M / s_min)` competitive-ratio lower bound | `naive_two_job_cost`, `naiveAltSchedule_valid_and_cost`, `naive_competitive_ratio_tendsto`, `naive_competitive_ratio_lower_bound` |
| §3.1 (L444–448) | Exponential offline Smith's rule (`s_i x^{p_i} / (x^{p_i} - 1)`) optimality over all preemptive schedules | `exp_offline_swap_iff`, `exp_offline_smith_optimal` |
| §3.2 (L470) | Optimal cost decomposition `L_OPT + E_OPT ≤ C_OPT` | `opt_decomposition_bound` |
| §3.2 Case 1 (L479–496) | Potential Lemma for HPF against any valid schedule (`x > 1`) | `isHPF_iff_isLLF`, `llf_exists_active_le_height`, `potential_lemma`, `llf_all_on_time_of_valid` |
| §3.2 Case 1 (L479, 598, 632, 635, 698) | HPF is `(2x - 1) / (x - 1)`-competitive for all `x > 1` (and `≤ 3 ≤ 4` for `x ≥ 2`) | `llf_tail_count_le`, `hpf_exp_competitive`, `hpf_exp_competitive_le_three`, `hpf_exp_competitive_le_four` |
| §3.2 Case 1 (L593) | Cascading `n` identical jobs lower bound converging to `x / (x - 1)` | `hpf_identical_jobs_cascade_costs`, `hpf_cascade_ratio_tendsto` |
| §3.2 Case 1 (L611–630) | Group-swap strict inequality and exact closed form (`x ≥ 2`) | `group_swap_inequality` |
| §3.2 Case 2 (L637–644) | HWF maximum-weight domination and `n`-competitiveness on linear jobs | `hwf_max_weight_le`, `lin_cost_during_busy_hwf_slots_le`, `hwf_lin_competitive` |
| §3.2 Case 3 (L645–670) | Exponential-linear pairwise ratio bounds and global linear-cost bound during exponential steps | `exp_lin_pairwise_ratio_le`, `exp_lin_ratio_le_log_add_one`, `exp_lin_ratio_le_log_of_lt`, `exp_lin_literal_no_plus_one_counterexample`, `lin_cost_during_exp_steps_le` |
| §3.2 Case 4 & Alg. 1 (L466–468, 671–698) | Scale-invariant Algorithm 1 (`θ = √(M * s_min)`) Case 4 and overall competitive ratio, plus literal-threshold disproof | `alg1_scaled_exp_competitive`, `alg1_scaled_competitive_general`, `alg1_scaled_competitive_paper_bound`, `alg1_literal_threshold_unbounded`, `alg1_literal_threshold_refuted_concrete` |
| §4 Alg. 2 (L699–701) | Always-Exponential-Before-Linear (`IsExpFirstAlg`) general and `n log_x(M n / s_min)` regime bounds, plus unguarded counterexample | `isHPF_restrictExp_of_isExpFirstAlg`, `alg2_competitive_general`, `alg2_competitive_paper_bound`, `alg2_literal_unguarded_counterexample` |
| Joint non-vacuity | Non-degenerate 4-job (`\|L\| = 2, \|E\| = 2, x = 2, M = 16, s_min = 1`) witness for headline bounds | `mixed_algorithms_nonvacuity_witness` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2301.10377`), we documented and resolved four mathematical subtleties with explicit Lean counterexamples and sharp repairs under standard Lean axioms:

1. **Scale-invariance of the Algorithm 1 threshold (`main.tex:467–468`, Section 3.2)**: Line 467 writes the exponential preemption threshold as $s'_{i'} x^{t_{i'}} > \sqrt{M / s_{\min}}$ (and line 468 briefly states "if the exponential queue is not empty, process the exponential job"), comparing a dimensional potential against a dimensionless ratio. When all linear weights and exponential starting penalties are uniformly rescaled to $M = s_{\min} = 2^{-K}$ with $x = 2$, the literal threshold $\sqrt{M / s_{\min}} = 1$ forces every valid threshold schedule on the 2-job instance (`scaledCounterexampleLin K`, `scaledCounterexampleExp K`) to delay the unit exponential job for all $K$ steps, yielding competitive ratio $(2^{K+1} + K) / (K + 3) \to \infty$ even though $M / s_{\min} = 1$ and $n = 2$ (`alg1_literal_threshold_unbounded`; concrete refutation exceeding the claimed bound $6$ at $K = 10$ in `alg1_literal_threshold_refuted_concrete`). Replacing the threshold by the scale-invariant threshold $\theta = \sqrt{M s_{\min}}$ — which matches the $\sqrt{s_{\min}}\sqrt{M}$ quantity appearing in lines 678–680 of Case 4 — yields the sharp Case 4 bound $\frac{2x-1}{x-1}\sqrt{M / s_{\min}} E_{\mathrm{OPT}}$ (`alg1_scaled_exp_competitive`) and recovers the paper's exact overall competitive ratios $\frac{2x-1}{x-1}\sqrt{M / s_{\min}} + n \log_x(M n / s_{\min})$ and $4\sqrt{M / s_{\min}} + n \log_x(M n / s_{\min})$ whenever $x \ge 2$, $M \ge s_{\min}$, and $M n / s_{\min} \ge x$ (`alg1_scaled_competitive_paper_bound`, plus unconditional `alg1_scaled_competitive_general`).

2. **Additive $+1$ term in Case 3 (`main.tex:663, 670`, Section 3.2)**: Line 663 explicitly notes that the pairwise Case 3 ratio is bounded by $\log_x(M k / s'_i) + 1$ and drops the $+1$ as asymptotically small. Without $+1$, the literal inequality fails at $x = 2, M = s'_i = 1, k = 1, t_i = 1$, where the ratio is $1/5 > 0 = \log_2 1$ (`exp_lin_literal_no_plus_one_counterexample`). We prove the exact pairwise bound with $+1$ (`exp_lin_ratio_le_log_add_one`), the exact bound without $+1$ when $t_i \le \log_x(M k / s'_i)$ (`exp_lin_ratio_le_log_of_lt`), and absorb the $+1$ globally inside `lin_cost_during_exp_steps_le` so no extra constant remains in the final mixed bounds `alg1_scaled_competitive_paper_bound` and `alg2_competitive_paper_bound`.

3. **Regime guard for Section 4's $n \log_x(M n / s_{\min})$ bound (`main.tex:701`, Section 4)**: Without a lower bound on $M n / s_{\min}$, the expression $n \log_x(M n / s_{\min})$ can be strictly smaller than $1$ even when $M = s_{\min} = 1$ (e.g., $x = 10, n = 2$ gives $2 \log_{10} 2 < 1$), which no valid schedule can satisfy (`alg2_literal_unguarded_counterexample`). We formalize both an unconditional bound valid for all $x \ge 2$ and all nonempty finite job sets (`alg2_competitive_general`) and the paper's exact $n \log_x(M n / s_{\min})$ bound whenever $M n / s_{\min} \ge x^4$ (`alg2_competitive_paper_bound`).

4. **Intermediate algebraic typos whose conclusions hold**: In three derivations, intermediate display lines contain typographical slips while the claimed final inequalities hold verbatim as formalized:
   - `main.tex:446` (Section 3.1): extraneous $s_j, s_i$ factors appear in the denominators $x^{t_i}-1$ and $x^{t_j}-1$, while the resulting exponential Smith's rule at line 448 is proved optimal offline over all preemptive schedules (`exp_offline_smith_optimal`).
   - `main.tex:624` (Section 3.2, Case 1): the closed-form equality holds at $x = 2$, while the general closed form is $y x + (y - \varepsilon) x (x^{n_2} - 1)/(x - 1)$ and the resulting strict group-swap inequality at line 627 holds for all $x \ge 2$ (`group_swap_inequality`).
   - `main.tex:640` (Section 3.2, Case 2): the denominator prints $w_{i_j}$ instead of $w_{i_k}$, while the resulting $n$-competitiveness of HWF holds as stated (`hwf_lin_competitive`).
