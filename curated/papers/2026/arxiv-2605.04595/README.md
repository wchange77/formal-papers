# Queueing-Theoretic Stability Analysis of LLM Inference with KV Cache Memory Constraints (`arXiv:2605.04595v1`)

Lean 4 formalization of Chengyi Nie, Nian Si, and Zijie Zhou, *"A Queueing-Theoretic Framework for Stability Analysis of LLM Inference with KV Cache Memory Constraints"* (`arXiv:2605.04595v1`), proved under standard Lean axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Chengyi Nie, Nian Si, and Zijie Zhou, *"A Queueing-Theoretic Framework for Stability Analysis of LLM Inference with KV Cache Memory Constraints"* (`arXiv:2605.04595v1`), together with their formal resolutions and counterexamples in `Papers.arxiv_2605_04595`.

### 1. Off-by-one algebraic closed forms for remaining memory demand $v_i(t)$ (`proof.tex`, lines 98–109)

- **Source location**: `proof.tex`, lines 90–109 (Section A, Proof of Theorem 2).
- **Source statement**: For an uncompleted prompt $i \in S^{(t)}$ with prompt length $s_i$, decode length $o_i$, chunk size $\hat{s}$ dividing $s_i$, completed prefill chunk index $c_i^t \in \{1, \dots, s_i/\hat{s}\}$, and completed decode token index $d_i^t \in \{0, \dots, o_i\}$, lines 90–96 define the remaining cumulative KV cache memory demand $v_i(t)$ by the arithmetic progression
  $$v_i(t) := \begin{cases} \bigl((c_i^t+1)\hat{s} + \dots + s_i + (s_i+1)\bigr) + (s_i+2) + \dots + (s_i+o_i), & \text{if } c_i^t < s_i/\hat{s}, \\ (s_i + d_i^t + 1) + \dots + (s_i + o_i), & \text{if } c_i^t \ge s_i/\hat{s}. \end{cases}$$
  Lines 98–109 then write the simplified closed forms
  $$v_i(t) := \begin{cases} \frac{1}{2}(c_i^t \hat{s} + s_i)\left(\frac{s_i}{\hat{s}} - c_i^t + 1\right) + o_i s_i + \frac{(1+o_i)o_i}{2}, & \text{if } c_i^t < s_i/\hat{s}, \\ s_i(o_i - d_i^t + 1) + \frac{(o_i - d_i^t + 1)(o_i + d_i^t)}{2}, & \text{if } c_i^t \ge s_i/\hat{s}. \end{cases}$$
- **Note**: Both simplified expressions include one extra term of the arithmetic series (corresponding to $j = c_i^t$ in the prefill sum and $j = d_i^t$ in the decode sum):
  1. When $c_i^t < s_i/\hat{s}$, the prefill sum $\sum_{j = c_i^t + 1}^{s_i/\hat{s}} j\hat{s}$ has $s_i/\hat{s} - c_i^t$ terms from $(c_i^t + 1)\hat{s}$ to $s_i$, so its exact value is $\frac{1}{2}((c_i^t + 1)\hat{s} + s_i)(s_i/\hat{s} - c_i^t)$. The printed expression exceeds this by $c_i^t \hat{s}$.
  2. When $c_i^t \ge s_i/\hat{s}$, the decode sum $\sum_{j = d_i^t + 1}^{o_i} (s_i + j)$ has $o_i - d_i^t$ terms from $s_i + d_i^t + 1$ to $s_i + o_i$, so its exact value is $s_i(o_i - d_i^t) + \frac{(o_i - d_i^t)(o_i + d_i^t + 1)}{2}$. The printed expression exceeds this by $s_i + d_i^t$.
- **Counterexample**: Take $\hat{s} = 1$, $s_i = 2$, and $o_i = 2$:
  - For a request in the prefill phase with $c_i^t = 1 < 2/1$ and $d_i^t = 0$, the defining sum gives $v_i(t) = 2 + 3 + 4 = 9$, whereas the printed formula evaluates to $\frac{1}{2}(1 + 2)(2 - 1 + 1) + 4 + 3 = 10 = 9 + 1 \cdot 1$.
  - For a request in the decode phase with $c_i^t = 2 \ge 2/1$ and $d_i^t = 1$, the defining sum gives $v_i(t) = 4$, whereas the printed formula evaluates to $2(2 - 1 + 1) + \frac{(2 - 1 + 1)(2 + 1)}{2} = 7 = 4 + (2 + 1)$.
- **Formalization resolution**: `remDemand` in `Papers/arxiv_2605_04595/Defs.lean` defines $v_i(t)$ directly from the defining arithmetic series (lines 90–96), preserving the single-step telescoping identity `remDemand_eq_stepDemand_add_advance` and the Foster–Lyapunov drift bound. The exact repaired closed forms are proved in `remDemand_lt_eq_closedForm` and `remDemand_ge_eq_closedForm`, the exact excess terms $c_i^t \hat{s}$ and $s_i + d_i^t$ are proved in `proof_tex_branch1_discrepancy` and `proof_tex_branch2_discrepancy`, and the strict inequalities for the counterexample above are verified in `proof_tex_closedForm_counterexamples`.

## Source & Attribution

- **Title**: *A Queueing-Theoretic Framework for Stability Analysis of LLM Inference with KV Cache Memory Constraints*
- **Author(s)**: Chengyi Nie, Nian Si, Zijie Zhou
- **Copyright**: Copyright © 2026 Chengyi Nie, Nian Si, Zijie Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04595 (`arXiv:2605.04595v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, intermediate lemmas, and main theorems of `arXiv:2605.04595v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Chunked prefill and decode KV cache model** (`model.tex`): active and waiting request states `(s_i, o_i, c_i, d_i)` with chunk size $\hat{s}$, KV cache capacity constraint $M$, lifetime cumulative memory footprint $g(s, o)$, remaining demand $v_i(t)$, single-step demand, and feasible/work-conserving continuous batching (including FCFS and active-first policies).
- **Critical processing rate and memory slack** (`theory.tex`):
  $$\mu = \frac{M}{\bar{b}\,\mathbb{E}_{(s,o) \sim p}[g(s, o)]}, \qquad \delta = \frac{\mathrm{ess\,sup}_{(s,o) \sim p}(s + o)}{M}.$$
- **Theorem 1 — Overload instability** (`theory.tex`; `proof.tex`): when $\lambda > \mu$, under any feasible scheduling policy, the total remaining memory demand, total unprocessed tokens, and total number of requests in the system all diverge almost surely to $+\infty$, and no `sysRemDemand`-integrable invariant probability measure exists.
- **Theorem 2 — Stability under work-conserving continuous batching** (`theory.tex`; `proof.tex`): when $\lambda < \mu(1 - \delta)$, every work-conserving continuous-batching policy satisfies a one-step Foster–Lyapunov drift bound outside the finite sublevel $\{x : V(x) \le K\}$ with $K = (\sup_{s,o} g(s,o)) M$, yielding positive recurrence and a unique stationary probability measure both for any irreducible policy kernel on `ValidSystemState` and unconditionally on the communicating class `ReachableSystemState` (including under Poisson slot arrivals $\mathrm{Po}(\lambda \bar{b})$).
- **Piecewise-stationary mixture rate and multi-GPU provisioning** (`numerical.tex`, lines 60–66; `conclusion.tex`, line 4): the harmonic-mean rate identity $\mu_{\mathrm{mix}} = \bigl(\sum_\ell q_\ell / \mu_\ell\bigr)^{-1}$ and the replica count threshold $\lfloor \lambda / \mu_{\mathrm{eff}} \rfloor + 1 \le N$.
- **Empirical measurements**: hardware benchmarks and simulation plots (`numerical.tex`, `Numappend.tex`, `HeavytailAppend.tex`) are experimental evaluations outside the formal theorem statements.

## Module Overview

- `Papers/arxiv_2605_04595.lean`: top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2605_04595/Defs.lean`: core request/queue carriers (`ActiveRequest`, `QueueState`, `ValidRequestDist`), lifetime memory `lifetimeMemory`, remaining demand `remDemand` and closed-form identities, single-step telescoping identity `remDemand_eq_stepDemand_add_advance`, `processingRate`, and `memorySlack`.
- `Papers/arxiv_2605_04595/Batching.lean`: `IsFeasibleBatch`, `IsWorkConservingBatch`, `BatchingPolicy` (`fcfsPolicy`, `priorityPolicy`, `activeFirstPolicy`), single-slot recursion `remDemand_sum_stepRequests`, saturation bound `workConserving_saturation_of_gt_threshold`, and communicating-class irreducibility `isIrreducible_reachableQueueKernel`.
- `Papers/arxiv_2605_04595/Overload.lean`: general feasible slot transitions `FeasibleSlotStep`, trajectory lower bound `totalRemDemand_trajectory_lower_bound`, compound arrival strong law `tendsto_slotBatchDemand_rate_ae`, Theorem 1 (`overload_unbounded_queue`, `overload_unbounded_queue_infinitePi`, `overload_unbounded_queue_poisson`), and joint non-vacuity witness `overload_nonvacuous_witness`.
- `Papers/arxiv_2605_04595/Stability.lean`: sublevel finiteness `finite_lyapunovSublevel`, Foster–Lyapunov drift inequality `foster_drift_llmQueueKernel`, Theorem 2 (`stable_of_lt_processingRate_mul_one_sub`, `stable_reachable_of_lt_processingRate_mul_one_sub`, `stable_reachable_poisson_of_lt_processingRate_mul_one_sub`), `not_invariant_of_overload`, `mixtureProcessingRate_eq_inv_sum`, `multiGPU_per_worker_rate_lt_iff`, and joint non-vacuity witness `stable_nonvacuous_witness`.
- `## Formalization Notes`: algebraic closed-form discrepancies in `proof.tex` lines 98–109 with formal proofs and counterexamples.
