# Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking interaction

## Formalization Notes

The notes below record four minor mathematical discrepancies identified during the Lean 4 formalization of Elisa Continelli and Cristina Pignotti, *Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking interaction* (`arXiv:2306.07658v1`, `main.tex`). Each item is witnessed by a formally verified counterexample in `Papers.arxiv_2306_07658.Errata` and resolved by a sharp amended theorem in the main development.

### 1. Step-size condition in the one-step history diameter bound ((3.44), Section 3)

- **Location in `arXiv:2306.07658v1`**: `main.tex`, lines 545–547 (inequality (3.44) in Lemma 3.7 at lines 539–548), which states
  $$D_{n+1} \le e^{-KT} d(t_n) + (1 - e^{-KT}) D_n$$
  for all $n \ge 0$ without assuming $\tau \le t_{n+1} - t_n$.
- **Note**: By Definition 3.1 (`main.tex`, lines 482–484), $D_{n+1} = \max_{i,j} \max_{s,t \in [t_{n+1}-\tau, t_{n+1}]} |x_i(s) - x_j(t)|$. When $t_{n+1} - t_n < \tau$, the interval $[t_{n+1}-\tau, t_{n+1}]$ extends earlier than $t_n$ into $[t_{n+1}-\tau, t_n)$, where trajectories depend on the earlier history bound $D_n$ rather than the instantaneous diameter $d(t_n)$ at $t_n$. Even with $\psi \equiv 1$ and $\alpha \equiv 1$, if agents coincide at $t_0 = 0$ ($d(0) = 0$) after differing on $[-2, -1]$ ($D_0 \le 1$, e.g., $x_1(s) \equiv 0$ and $x_2(s) = \max(0, \min(1, -2s - 1))e_0$), then $x_2(-1) = e_0$ while $x_2(1) = 0$, giving $D_1 \ge |x_2(-1) - x_2(1)| = 1 > 1 - e^{-1} \ge e^{-KT} d(t_0) + (1 - e^{-KT}) D_0$.
- **Formal counterexample**: `Papers.arxiv_2306_07658.Errata.erratum_section3_one_step_history_bound` (2 agents in $\mathbb{R}$, $\tau = 2$, $\psi \equiv 1$, $\alpha \equiv 1$, $t_n = n$, $T = 1$, $\bar{\alpha} = 1$, $d(t_0) = 0$, $D_0 \le 1$, $D_1 \ge 1$).
- **Formalized statement**: `Papers.arxiv_2306_07658.historyDiameter_tseq_succ_le_weighted_sum` proves (3.44) under the explicit step-size assumption $\tau \le t_{n+1} - t_n$ ((3.49)).

### 2. Time-shift constant $3T - \tau$ in Theorem 3.1 ((3.32), Section 3)

- **Location in `arXiv:2306.07658v1`**: `main.tex`, lines 416–423 (Theorem 3.1, (3.32)) and lines 729–735, which state
  $$d(t) \le e^{-\tilde{\gamma}(t - 3T + \tau)} D_0, \qquad \forall t \ge 0,$$
  under the `(WF)` weight assumption (2.8) alone without requiring $\tau \le t_{n+1} - t_n$ ((3.49)).
- **Note**: When $\tau > 3T$, we have $3T - \tau < 0$, so at $t = 0$ the right-hand side satisfies $e^{-\tilde{\gamma}(0 - 3T + \tau)} D_0 < D_0$ whenever $\tilde{\gamma} > 0$ and $D_0 > 0$. Taking constant initial histories $x_1(s) \equiv 0$, $x_2(s) \equiv e_0$ on $[-\tau, 0]$ gives $d(0) = D_0 = 1 > e^{-\tilde{\gamma}(\tau - 3T)} D_0$ for every $\tilde{\gamma} > 0$. (In addition, if $\alpha$ vanishes on $[0, 1]$ under `(WF)`, the bound also fails at $t = 1$ with $d(1) = D_0 = 1$.)
- **Formal counterexample**: `Papers.arxiv_2306_07658.Errata.erratum_section3_consgen_time_shift` (2 agents in $\mathbb{R}$, $\tau = 4$, $\psi \equiv 1$, $\alpha \equiv 1$, $t_n = n$, $T = 1$, $\bar{\alpha} = 1$, $d(0) = D_0 = 1$).
- **Amended statements**:
  - `Papers.arxiv_2306_07658.delayed_exp_decay` and `Papers.arxiv_2306_07658.delayed_exp_decay_uniform` prove exponential decay under `(WF)` alone (with no upper bound on $\tau$) by passing to a $\tau$-separated subsequence (`IsWFWeight.exists_delayed_subseq`, replacing $T$ by $T + \tau$), giving the unconditional delay shift $3T + 2\tau$:
    $$d(t) \le e^{-\tilde{\gamma}(t - (3T + 2\tau))} D_0, \qquad \forall t \ge 0.$$
  - `Papers.arxiv_2306_07658.delayed_exp_decay_of_step_lb` recovers the exact shift $3T - \tau$ of (3.32) whenever the step-size bound $\tau \le t_{n+1} - t_n$ ((3.49)) holds.

### 3. Unshifted exponential decay factor $e^{-Ct}$ in the Section 4 continuum theorem

- **Location in `arXiv:2306.07658v1`**: `main.tex`, lines 798–805 (Theorem 4.1), which writes $d_X(\mu_t) \le (\max_{s \in [-\tau, 0]} d_X(g_s)) e^{-Ct}$ for all $t \ge 0$ without a warm-up shift $t_0 \ge 0$.
- **Note**: The `(WF)` assumption allows $\alpha$ to vanish on $[0, 1]$ (e.g., $\alpha(t) = \max(0, -\sin(\pi t))$ with $T = 2$, $t_n = 2n$, $\bar{\alpha} = 2/\pi$). With constant initial datum $g_s = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_{e_0}$ on $[-1, 0]$ ($\tau = 1$) and $\psi \equiv 1$, the velocity field $F[\mu_{t-1}]$ vanishes identically on $[0, 1]$ and $\mu_t = g_0$ is constant on $[0, 1]$, so $d_X(\mu_1) = 1 > e^{-C \cdot 1} = \bigl(\max_{s \in [-1, 0]} d_X(g_s)\bigr) e^{-C \cdot 1}$ for every $C > 0$.
- **Formal counterexample**: `Papers.arxiv_2306_07658.Errata.erratum_section4_time_shift` ($\tau = 1$, $\psi \equiv 1$, $g_s = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_{e_0}$ on $[-1, 0]$, $\alpha(t) = \max(0, -\sin(\pi t))$ with $T = 2$, $t_n = 2n$, $\bar{\alpha} = 2/\pi$).
- **Amended statements**: `Papers.arxiv_2306_07658.continuum_exp_decay` and `Papers.arxiv_2306_07658.continuum_exp_decay_uniform` (delayed case, unconditional shift $2T + \tau$), `Papers.arxiv_2306_07658.continuum_exp_decay_of_step_lb` (shift $2T - \tau$ under (3.49)), and `Papers.arxiv_2306_07658.continuum_zero_delay_exp_decay` (undelayed case $\tau = 0$, shift $T$).

### 4. Slice-wise initial bound $\max_{s \in [-\tau, 0]} d_X(g_s)$ in the Section 4 continuum theorem

- **Location in `arXiv:2306.07658v1`**: `main.tex`, lines 798–805 (Theorem 4.1), which uses $\max_{s \in [-\tau, 0]} d_X(g_s)$ (the supremum of single-slice support diameters) in place of the joint history support diameter $D_0 = \operatorname{diam}\bigl(\bigcup_{s \in [-\tau, 0]} \operatorname{supp}(g_s)\bigr)$.
- **Note**: When $\tau > 0$ and the support of $g_s$ translates across $[-\tau, 0]$, every individual slice $g_s$ can have small diameter while $\bigcup_{s \in [-\tau, 0]} \operatorname{supp}(g_s)$ has large diameter. With state-dependent influence $\psi(x, y)$ that is small for $x \le 1$ and $1$ for $x \ge 2$, two particles moving together at distance $2$ across $[-2, 0]$ (so $d_X(g_s) = 2$ for every $s \in [-2, 0]$) experience asymmetric attraction to the delayed cloud on $[0, 1]$ and separate to distance $d_X(\mu_1) > 3 > 2 \ge \bigl(\sup_{s \in [-2, 0]} d_X(g_s)\bigr) e^{-C \cdot 1}$ for every $C > 0$.
- **Formal counterexample**: `Papers.arxiv_2306_07658.Errata.erratum_section4_slice_diameter` ($\tau = 2$, $\alpha \equiv 1$, $\psi(x, y) = \tfrac{1}{20} + \tfrac{19}{20}\max(0, \min(1, x_1 - 1))$, $g_s = \tfrac{1}{2}\delta_{(-5s)e_0} + \tfrac{1}{2}\delta_{(-5s+2)e_0}$).
- **Formalized statement**: `Papers.arxiv_2306_07658.continuum_exp_decay` replaces $\max_{s \in [-\tau, 0]} d_X(g_s)$ by `historySupportDiameter` $D_0 = \operatorname{diam}\bigl(\bigcup_{s \in [-\tau, 0]} \operatorname{supp}(g_s)\bigr)$, matching Theorem 3.1 of Section 3.

## Source & Attribution

- **Title**: *Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking interaction*
- **Author(s)**: Elisa Continelli, Cristina Pignotti
- **Copyright**: Copyright © 2023 Elisa Continelli, Cristina Pignotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.07658 (`arXiv:2306.07658v1`); DOI: https://doi.org/10.3934/mcrf.2024029 (*Mathematical Control and Related Fields*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of all definitions, lemmas, theorems, remarks, and proofs in Sections 2, 3, and 4 of Continelli and Pignotti (`arXiv:2306.07658v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Undelayed Hegselmann-Krause model with attractive-lacking weights)**:
  - Standing positivity, boundedness, and Lipschitz hypotheses on the influence kernel $\psi : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ and the `(WF)` integrability hypothesis on the weight $\alpha : [0, \infty) \to [0, 1]$ ((2.8)).
  - Lemmas 2.2–2.7 and Remark 2.4: scalar projection envelope ((2.10)), uniform trajectory norm preservation ((2.17)), exponential inner-product comparison ((2.18)), single-step diameter contraction $d(t_n) \le C d(t_{n-1})$ ((2.21)), and exponential consensus Theorem 2.1 ((2.9)), together with a non-degenerate global ODE solution witness.
- **Section 3 (Delayed Hegselmann-Krause model with constant time delay $\tau \ge 0$)**:
  - Lemmas 3.2, 3.3, 3.5, 3.7, and 3.8 (with Remarks 3.4 and 3.6): uniform history norm bound ((3.41)), monotone history diameter decay ((3.40)), exponential inner-product comparison ((3.43)), one-step history diameter inequality ((3.44) under the step-size condition $\tau \le t_{n+1} - t_n$), two-step diameter contraction $d(t_n) \le C D_{n-2}$ ((3.50)), exponential consensus Theorem 3.1 ((3.32) and (3.54)–(3.56)), zero-delay comparison remarks ($\tau = 0$), and a non-degenerate global retarded-ODE solution witness.
- **Section 4 (Mean-field continuum PDE in the 1-Wasserstein space)**:
  - The continuity equation $\partial_t \mu_t + \operatorname{div}(F[\mu_{t-\tau}]\mu_t) = 0$ ((4.57)–(4.59)), the `1`-Wasserstein space $(\mathcal{P}_1(\mathbb{R}^d), d_1)$, compact support diameters $d_X[g]$ and $D_n$, characteristic flow representation, and the continuum exponential consensus theorem (Theorem 4.1, supplying the full proof omitted in the source text).
- **Source Discrepancies & Adjusted formulations**:
  - Four minor inequalities in Sections 3 and 4 require slightly stronger standing hypotheses or modified shift/initial-diameter constants as stated in `arXiv:2306.07658v1`; each is documented in `## Formalization Notes`, witnessed by a formal counterexample in `Papers.arxiv_2306_07658.Errata`, and proved in sharp amended form in `DelayedBounds`, `Delayed` (shifts `3T - τ` / `3T + 2τ`), and `Continuum` (using `historySupportDiameter` with shifts `2T - τ` / `2T + τ`, or `T` when `τ = 0`).

## Module Map

| Module | Paper Section | Key Formalized Declarations |
| --- | --- | --- |
| `Papers.arxiv_2306_07658.Defs` | Sections 1–3 ((2.8), (2.1)–(2.2), (3.26)–(3.31), Def. 2.1) | `IsWFWeight`, `IsWFWeight.exists_delayed_subseq`, `agentDiameter`, `historyDiameter`, `IsUndelayedSol`, `IsDelayedSol`, `isDelayedSol_zero_iff_isUndelayedSol`, `ConvergesToConsensus`, Grönwall comparison lemmas |
| `Papers.arxiv_2306_07658.Undelayed` | Section 2 (Lemmas 2.2–2.7, Remark 2.4, Thm. 2.1) | `le_max_inner_of_isUndelayedSol`, `min_inner_le_of_isUndelayedSol`, `norm_le_initMax_of_isUndelayedSol`, `inner_sub_le_of_isUndelayedSol`, `undelayedContractConst`, `agentDiameter_tseq_succ_le_mul_of_isUndelayedSol`, `undelayed_exp_decay`, `convergesToConsensus_of_isUndelayedSol`, `exists_nondegenerate_isUndelayedSol` |
| `Papers.arxiv_2306_07658.DelayedBounds` | Section 3 (Lemmas 3.2, 3.3, 3.5, 3.7, Remarks 3.4, 3.6, (3.41), (3.40), (3.43), (3.44)) | `inner_bounds_of_isDelayedSol`, `norm_le_initHistoryMax_of_isDelayedSol`, `psiMinOnBall_le_of_isDelayedSol`, `inner_sub_le_of_isDelayedSol`, `historyDiameter_tseq_succ_le_weighted_sum` |
| `Papers.arxiv_2306_07658.Delayed` | Section 3 (Lemma 3.8, Thm. 3.1, Remarks 3.9–3.10) | `delayedContractConst`, `agentDiameter_tseq_le_mul_historyDiameter_of_isDelayedSol`, `delayed_exp_decay_of_step_lb`, `delayed_exp_decay`, `delayed_exp_decay_uniform`, `convergesToConsensus_of_isDelayedSol`, `delayed_τ0_rate_ge_undelayed_rate`, `delayed_zero_delay_exp_decay`, `exists_nondegenerate_isDelayedSol` |
| `Papers.arxiv_2306_07658.MeanField` | Section 4 ((4.57)–(4.59), $d_1$, $d_X[g]$) | `hkVelocity`, `IsCbCoupling`, `wassersteinOneDist_eq_sInf_integral`, `wassersteinOne_completeSpace`, `supportDiameter`, `historySupportDiameter`, `WeakContinuumSolOn`, `IsContinuumHKSol`, `ConvergesToContinuumConsensus` |
| `Papers.arxiv_2306_07658.ContinuumFlow` | Section 4 (well-posedness of characteristics & support ball) | `hkVelocity_continuous`, `hkVelocity_lipschitzOn_closedBall`, `isContinuityEquation_of_isContinuumHKSol`, `apriori_support_subset_closedBall`, `exists_flow_of_isContinuumHKSol` |
| `Papers.arxiv_2306_07658.ContinuumBounds` | Section 4 (continuum analogues of Lemmas 3.2, 3.3, 3.5, Remarks 3.4, 3.6, (3.44)) | `historySupportDiameterAt`, `inner_bounds_of_isContinuumHKSol`, `norm_le_initHistorySupportRadius_of_isContinuumHKSol`, `historySupportDiameterAt_tseq_succ_le_weighted_sum` |
| `Papers.arxiv_2306_07658.Continuum` | Section 4 (Theorem 4.1) | `continuumContractConst`, `supportDiameter_tseq_le_mul_historySupportDiameterAt_of_isContinuumHKSol`, `continuum_exp_decay_of_step_lb`, `continuum_exp_decay`, `continuum_exp_decay_uniform`, `continuum_zero_delay_exp_decay`, `convergesToContinuumConsensus_of_isContinuumHKSol` |
| `Papers.arxiv_2306_07658.Errata` | Sections 3 & 4 counterexamples | `erratum_section3_one_step_history_bound`, `erratum_section3_consgen_time_shift`, `erratum_section4_time_shift`, `erratum_section4_slice_diameter` |
