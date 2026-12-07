# Cactus: Constrained Acceptance Speculative Sampling

Lean 4 formalization of the theoretical framework and guarantees from `arXiv:2604.04987v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer strictly to the compiled text of Yongchang Hao and Lili Mou, *Cactus: Accelerating Auto-Regressive Decoding with Constrained Acceptance Speculative Sampling* (`arXiv:2604.04987v1`). Each discrepancy is witnessed by a compiling finite-alphabet counterexample on `PMF` satisfying all standing assumptions of the paper, together with the amended Lean statement.

---

### 1. Algorithm 1: Post-Block Token Distribution When All $m$ Draft Tokens Are Accepted ($c = m$)

- **Source location**: Section 2.1, Algorithm 1 (lines 9–10 of the algorithm).
- **Note**: Line 9 defines $c \gets \min\{j : u_j > \phi(x_{t+j} \mid \mathbf{x}_{<t+j})\} \cup \{m\}$, and line 10 unconditionally samples $x_{t+c} \sim g(\cdot \mid \mathbf{x}_{<t+c})$ using the recover distribution $g$ even when all $m$ drafted tokens are accepted ($c = m$). In exact speculative sampling, sampling from $g$ compensates for rejection and is required only when $c < m$; when $c = m$, drawing the bonus token from $g$ instead of the target distribution $h$ distorts subsequent token marginals.
- **Counterexample (`SpeculativeSampling.lean`)**: `literalAlgGenerate_counterexample_marginal` and `literalAlgGenerate_counterexample` construct a constant two-token vocabulary `Fin 2`, draft length $m = 1$, output horizon $K = 2$, draft distribution $p = (1/2, 1/2)$, and target distribution $h = (9/10, 1/10)$ (`g = δ_0`). Under the literal Algorithm 1 rule, the marginal probability of token `0` at index `1` equals `24 / 25` rather than `9 / 10`.
- **Formalized statement**: Drawing the post-exhaustion bonus token from $h(\cdot \mid \mathbf{x}_{<t+m})$ when $c = m$ (`repairedAlgBlock` and `repairedAlgGenerate`) restores exact distributional equivalence with `autoregressiveLaw h K pfx` for all $m, K$ (`repairedAlgGenerate_eq_autoregressiveLaw_of_specOneStep`, `repairedAlgGenerate_eq_autoregressiveLaw`).

---

### 2. Lemma 7 and Theorem 2: Unconstrained Root Existence, Domain Clamping, and Strict Convexity

- **Source location**: Section 2.2, Theorem 2, and Appendix A.2, Lemma 7 and proof of Theorem 2.
- **Statement discrepancies**:
  1. **Root existence and negative mass outside $[q(n), 1]$**: Theorem 2 specifies $\gamma^*$ as a root of $\Phi(\gamma) = q(n) f(\gamma / q(n)) + (1 - q(n)) f((1 - \gamma)/(1 - q(n))) = \delta$ on $[q(n), +\infty)$ clamped into $[q(n), 1]$. When $\delta > D_f(\delta_n \Vert q)$, $\Phi(\gamma) = \delta$ has no root in $[q(n), 1]$ at all; furthermore, for $\gamma > 1$ the second argument $(1 - \gamma)/(1 - q(n))$ is strictly negative and leaves the domain $\mathbb{R}_+$ of $f$.
  2. **Non-uniqueness and suboptimal roots without strict convexity**: Lemma 7's proof concludes that proportional reallocation is the unique minimizer for any convex $f$, and Theorem 2 allows "any root" of $\Phi(\gamma) = \delta$. For convex generators $f$ that are flat on an interval around $1$ (not strictly convex on $(0, \infty)$), both claims fail: non-proportional allocations can attain the same minimal subset sum, and a smaller root of $\Phi(\gamma) = \delta$ in $[q(n), 1]$ can achieve strictly smaller acceptance probability than the supremum feasible threshold.
- **Counterexamples (`ConstrainedOptimization.lean`)**:
  - `theorem2_kl_no_root_counterexample`: for KL divergence $f(t) = t \log t$, uniform $q = (1/2, 1/2)$ on `Fin 2`, $n = 0$, and $\delta = 1$, every $\gamma \in [1/2, 1]$ satisfies $\Phi(\gamma) \le \log 2 < 1$ (no root in $[1/2, 1]$) and every $\gamma > 1$ puts $(1 - \gamma)/(1/2) < 0$, while the optimal feasible threshold is `optGamma q f 1 0 = 1`.
  - `lemma1_flat_convex_nonunique_counterexample`: for the convex generator $f(t) = \max(0, |t - 1| - 1/2)$ (with $f(1) = 0$), uniform weights $q = (1/2, 1/2)$ on `Fin 2`, and $\alpha = 3/4$, the non-proportional allocation $h = (5/16, 7/16)$ attains the same subset sum $0$ as $h^* = (3/8, 3/8)$.
  - `theorem2_flat_convex_suboptimal_root`: for $f(t) = \max(0, |t - 1| - 1/2)$, $q = (1/2, 1/2)$, $p = (3/4, 1/4)$, $n = 0$, and $\delta = 0$, $\gamma = 1/2$ is a root of $\Phi(\gamma) = 0$ giving objective $2/3$, strictly below the optimal value $1$ attained by `optGamma q f 0 0 = 3 / 4`.
- **Formalized statement**: Defining $\gamma^* = \sup\{\gamma \in [q(n), 1] : D_f(\mathrm{propDist}(q, n, \gamma) \Vert q) \le \delta\}$ (`optGamma`) yields a feasible optimal solution `propDist q n (optGamma q f δ n)` for all convex generators $f$ on $(0, \infty)$ with $f(1) = 0$ (`general_solution_isOptimal`). When $f$ is additionally strictly convex on $(0, \infty)$, uniqueness holds for Lemma 7 (`minimalDiv_subset_unique`) and for the root of $\Phi(\gamma) = \delta$ in $[q(n), 1)$ whenever $\delta < D_f(\delta_n \Vert q)$ (`optGamma_unique_root_Ico`, and on $[q(n), 1]$ under right-continuity at $0$ in `optGamma_unique_root`).

---

### 3. Theorem 3: $\Gamma(0) = 0$ and Domination by $D_f(p \Vert q)$ Require Strictness at $1$ / Proportional Families

- **Source location**: Section 2.2, Theorem 3, and Appendix A.3 (proof of Theorem 3).
- **Note**: The proof writes that $\delta = 0$ forces $h_n = q$ for every feasible family $(h_n)_n \in \mathcal{H}_0$, yielding $\Gamma(0) = 0$, and states $D_f(h_{\mathrm{alg}} \Vert q) \le D_f(p \Vert q)$. When $f$ is merely convex (for example flat near $1$), $D_f(h_n \Vert q) = 0$ does not imply $h_n = q$, so non-reference families $h \in \mathcal{H}_0$ can produce an overall mixture $h_{\mathrm{alg}}$ whose $f$-divergence exceeds both $0$ and $D_f(p \Vert q)$.
- **Counterexample (`DivergenceBound.lean`)**: `theorem3_gamma_zero_flat_counterexample` takes $f(t) = \max(0, |t - 1| - 1/2)$, $q = (1/3, 1/3, 1/3)$, $p = (1/10, 1/2, 2/5)$, and $h = (q, (1/2, 1/6, 1/3), (1/2, 1/3, 1/6))$ on `Fin 3`. Every $h_n$ satisfies $D_f(h_n \Vert q) = 0$ ($h \in \mathcal{H}_0$), yet $h_{\mathrm{alg}} = (2/3, 1/6, 1/6)$ has $D_f(h_{\mathrm{alg}} \Vert q) = 1/6 > 1/15 = D_f(p \Vert q)$ and hence $\Gamma(0) \ge 1/6 > 0$.
- **Formalized statement**: Under `InformationTheory.HasStrictSupportingLineAtOne f` (which holds for every strictly convex generator including KL divergence $t \log t$), $D_f(h \Vert q) = 0 \iff h = q$ and therefore $\Gamma(0) = 0$ (`gammaBound_zero_eq_zero`, `hbound_theorem`). Independently of strictness at $1$, every proportional target family `fun n ↦ propDist q n (γ n)` with $q(n) \le \gamma_n \le 1$ stays pointwise between $p$ and $q$ (`algOverallDist_between_of_propDist`) and satisfies $D_f(h_{\mathrm{alg}} \Vert q) \le D_f(p \Vert q)$ (`pmfFDiv_algOverallDist_propDist_le`, `pmfFDiv_algOverallDist_optGamma_le`). Both properties hold simultaneously for KL divergence (`hbound_theorem_kl`).

---

### 4. Proposition 4 and Lemma 8: Sign Direction of the Off-Token Sum and Exclusion of $n$ in $m$

- **Source location**: Appendix A.4 (proof of Proposition 4, including the reformulated cross-entropy constraint and the upper-bound inequality for $\gamma$) and Lemma 8.
- **Statement discrepancies**:
  1. **Optimization direction in Lemma 8**: The reformulated cross-entropy constraint in Appendix A.4 writes the constraint as $\sum_i [q(i) - h(i)] \log(1/q(i)) \ge -\delta$, and both the proof of Proposition 4 and Lemma 8 state that placing all remaining mass $1 - \gamma$ on $m$ achieves the *minimal* value of $\sum_{i \ne n} [q(i) - h(i)] \log(1/q(i))$. Because $h(i)$ enters with a minus sign, concentrating mass on a token minimizing $\log(1/q(i))$ achieves the *maximal* value of $\sum_{i \ne n} [q(i) - h(i)] \log(1/q(i))$ (equivalently minimizing $\sum_{i \ne n} [h(i) - q(i)] \log(1/q(i))$ and the cross-entropy $H_\times(h, q)$).
  2. **Mode index $m = \mathrm{argmax}_i\, q(i)$ and division by $\log(q(m)/q(n))$**: Choosing $m = \mathrm{argmax}_i\, q(i)$ over all tokens $i \in V$ need not be distinct from $n$ when $n$ is a mode of $q$; if $m = n$ then the two-point ansatz collapses and $\log(q(m)/q(n)) = 0$, while taking an off-$n$ token with $q(m) < q(n)$ reverses the sign of $\log(q(m)/q(n))$ so that the Appendix A.4 upper-bound inequality for $\gamma$ does not hold.
- **Counterexamples (`TasAndCactus.lean`)**:
  - `tas_two_point_min_counterexample`: for $q = (1/4, 1/4, 1/2)$ on `Fin 3`, $n = 0$, $m = 2$, $\gamma = 0$, and $h = \delta_1$, the sum $\sum_{i \ne 0} (q(i) - h(i)) (-\log q(i))$ equals $-\log 2 < 0$, strictly less than the two-point value $0$.
  - `tas_ratio_mode_counterexample`: for $q = (3/4, 1/4)$ on `Fin 2`, $n = 0$ (the mode), $m = 1$, and $\delta = 0$, the optimal threshold is `tasOptGamma q 0 0 = 1`, whereas $\min((H(q) + 0 + \log q(1)) / \log(q(1)/q(0)), 1) = 3/4$.
- **Formalized statement**: Selecting $m \ne n$ maximizing $q(i)$ over $i \ne n$ yields maximal $\sum_{i \ne n} (q(i) - h(i))(-\log q(i))$ (`tas_two_point_sum_le`), minimal excess sum (`tas_two_point_excess_sum_le`), minimal cross-entropy (`pmfCrossEntropy_tasTwoPointDist_le`), and full TAS optimality (`tas_feasible_isOptimal_of_argmax`, `tas_feasible_isOptimal`). The ratio formula `tasOptGamma_eq_min_ratio` holds under $0 < q(n) < q(m)$, and the unit-threshold equivalence `tasOptGamma q δ n = 1 ↔ exp(-H(q) - δ) ≤ q(n)` holds unconditionally (`tasOptGamma_eq_one_iff`).

## Source & Attribution

- **Title**: *Cactus: Accelerating Auto-Regressive Decoding with Constrained Acceptance Speculative Sampling*
- **Author(s)**: Yongchang Hao, Lili Mou
- **Copyright**: Copyright © 2026 Yongchang Hao, Lili Mou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04987 (`arXiv:2604.04987v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical statements, definitions, algorithms, and proofs in **Sections 2.1–2.3 and Appendix A** of `arXiv:2604.04987v1` under standard Lean axioms:

- Generalized speculative sampling, optimal acceptance rates, one-step exact recovery, and autoregressive equivalence for the corrected multi-token algorithm (`Observation 1` and `Algorithm 1`).
- Constrained optimization over target distributions within an $f$-divergence ball, proportional reallocation (`Lemma 7`), and optimal threshold characterization (`Theorem 2`).
- Overall single-step algorithm divergence bound `D_f(h_alg ‖ q) ≤ min(Γ(δ), D_f(p ‖ q))`, monotonicity, continuity, and vanishing at `δ = 0` (`Theorem 3`), together with KL divergence specialization.
- Cross-entropy decomposition, Typical Acceptance Sampling (TAS) two-point optimality (`Lemma 8` and `Proposition 4`), Cactus second-order Taylor closed-form solution (`Corollary 5`), and low-probability conservativeness (`Corollary 6`).

**Scope boundaries**:
- Sections 3–5, Appendices B–C, and Figures 1–4 report empirical LLM evaluations (GSM8K, IFEval, GPQA, Spec-Bench) and qualitative case studies, which are outside the scope of mathematical formalization.
- In `Algorithm 1`, the unbounded `while not end` loop from `[BOS]` is modeled via exact prefix laws of arbitrary finite length `K` (`autoregressiveLaw` and `algGenerate`), matching all finite-horizon sequence distributions without introducing an artificial end-of-sequence stopping rule.
- Exact source discrepancies in `Algorithm 1`, `Lemma 7`, `Theorem 2`, `Theorem 3`, `Proposition 4`, and `Lemma 8`—each accompanied by a compiling finite-alphabet counterexample and a sharp amended theorem—are documented in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2604_04987.lean](Papers/arxiv_2604_04987/Umbrella.lean) | Umbrella re-export and `cactus_end_to_end_pipeline`. |
| [SpeculativeSampling.lean](Papers/arxiv_2604_04987/SpeculativeSampling.lean) | `specAcceptRate`, `specRecoverDist`, `specOneStep`, `autoregressiveLaw`, `literalAlgGenerate`, `repairedAlgGenerate`, and `literalAlgGenerate_counterexample`. |
| [ConstrainedOptimization.lean](Papers/arxiv_2604_04987/ConstrainedOptimization.lean) | `acceptObjective`, `IsFeasibleDiv`, `propDist`, `minimalDiv_subset_opt`, `minimalDiv_subset_unique`, `pmfFDiv_propDist_le`, `optGamma`, `general_solution_isOptimal`, and `Fin 2` witnesses. |
| [DivergenceBound.lean](Papers/arxiv_2604_04987/DivergenceBound.lean) | `algCondOut`, `algOverallDist`, `gammaBound`, `hbound_theorem`, `hbound_theorem_kl`, `hbound_fin_three_witness`, and `theorem3_gamma_zero_flat_counterexample`. |
| [TasAndCactus.lean](Papers/arxiv_2604_04987/TasAndCactus.lean) | `tas_crossEntropy_decomp`, `tasTwoPointDist`, `tasOptGamma`, `tas_feasible_isOptimal`, `bernoulliKL`, `cactusGamma`, `cactusDist`, `cactus_conservative`, and `tas_and_cactus_fin_three_witness`. |

Reusable finite-alphabet $f$-divergence results (discrete sum identities, betweenness contraction, first-argument mixture convexity, strict zero characterization, simplex continuity, compact sublevel sets, and subset Jensen inequalities) reside in `PaperLib.InformationTheory.FDivergence.Finite`.

## Source Correspondence

| Source Reference (`arXiv:2604.04987v1`) | Lean Declaration(s) |
|:--- |:--- |
| Observation 1 (Section 2.1) | `specAcceptRate`, `specRecoverDist`, `specOneStep_eq_target`, `specAcceptRate_le_of_specOneStep`, `expectedAcceptRate_le_of_specOneStep` |
| Algorithm 1 (Section 2.1) | `autoregressiveLaw`, `literalAlgBlock`, `literalAlgGenerate`, `repairedAlgBlock`, `repairedAlgGenerate`, `repairedAlgGenerate_eq_autoregressiveLaw`, `literalAlgGenerate_counterexample` |
| Objective (3) (Section 2.2) | `acceptObjective`, `IsFeasibleDiv` |
| Lemma 7 (Appendix A.2) | `minimalDiv_subset_opt`, `minimalDiv_subset_unique`, `pmfFDiv_propDist_le`, `lemma1_flat_convex_nonunique_counterexample` |
| Theorem 2 (Section 2.2, Appendix A.2) | `propDist`, `propProfileReal`, `optGamma`, `optGamma_eq_root_of_lt_one`, `optGamma_unique_root`, `general_solution_isOptimal`, `theorem2_kl_no_root_counterexample`, `theorem2_flat_convex_suboptimal_root` |
| Theorem 3 (Section 2.2, Appendix A.3) | `algCondOut`, `algOverallDist`, `algOverallDist_between_of_propDist`, `pmfFDiv_algOverallDist_propDist_le`, `gammaBound`, `hbound_theorem`, `hbound_theorem_kl`, `hbound_fin_three_witness`, `theorem3_gamma_zero_flat_counterexample` |
| Eq. (10) (Section 2.2, cross-entropy decomposition) | `tas_crossEntropy_decomp`, `tas_crossEntropy_decomp_real` |
| Lemma 8 (Appendix A.4) | `tasTwoPointDist`, `tas_two_point_sum_le`, `tas_two_point_excess_sum_le`, `pmfCrossEntropy_tasTwoPointDist_le`, `tas_two_point_opt`, `tas_two_point_min_counterexample` |
| Proposition 4 (Section 2.2, Appendix A.4) | `IsFeasibleCrossEntropy`, `tasOptGamma`, `tas_feasible_isOptimal`, `tas_one_feasible_iff`, `tasOptGamma_eq_one_iff`, `tasOptGamma_eq_min_ratio`, `tas_ratio_mode_counterexample` |
| Corollary 5 (Section 2.3, Appendix A.5) | `bernoulliKL`, `bernoulliKLTaylor2`, `cactusGammaRaw`, `cactusGamma`, `cactusDist`, `bernoulliKL_taylor2_eq`, `bernoulliKLTaylor2_eq_iff` |
| Corollary 6 (Section 2.3, Appendix A.6) | `bernoulliKL_lt_taylor2`, `bernoulliKL_le_taylor2`, `cactusGammaRaw_le_half_iff`, `cactus_conservative_of_approx_le_half`, `cactus_conservative`, `tas_and_cactus_fin_three_witness` |
