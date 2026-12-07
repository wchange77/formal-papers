# Bandit-Based Rate Adaptation for a Single-Server Queue (`arXiv:2512.12016v2`)

Lean 4 formalization of every mathematical definition, algorithm, lemma, theorem, and corollary
from Mevan Wijewardena, Kamiar Asgari, and Michael J. Neely, *Bandit-Based Rate Adaptation for a
Single-Server Queue* (`arXiv:2512.12016v2`), proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2512_12016`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Mevan
Wijewardena, Kamiar Asgari, and Michael J. Neely, *Bandit-Based Rate Adaptation for a Single-Server
Queue* (`arXiv:2512.12016v2`, `main.tex`). Each item below
provides a compiling Lean 4 counterexample satisfying all standing hypotheses of the paper together
with the amended statement proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Optimization of $\log^a(b x) / x^c$ on $[1, \infty)$ (Appendix C.1, Lemma 19, `main.tex:1115–1117`)

- **Compiled statement (`main.tex:1115–1117`)**: For positive real numbers $a, b, c$ and
  $f(x) = \log^a(bx) / x^c$, the maximum of $f$ on $[1, \infty)$ is stated to be
  $$\max\left\{\frac{\log^a(b)}{c},\; b^c \left(\frac{a}{ce}\right)^a\right\}.$$
- **Note**:
  1. When $b > e^{a/c}$ (so the unconstrained stationary point $x_0 = e^{a/c}/b$ lies strictly below
     $1$), $f$ is strictly decreasing on $[1, \infty)$, so its actual maximum on $[1, \infty)$ is
     $f(1) = \log^a(b)$. Both the stray factor $1/c$ in the first branch $\log^a(b)/c$ and the
     unconstrained stationary value $b^c (a/(ce))^a > \log^a(b)$ deviate from the true maximum.
  2. When $0 < b < 1$ and $a$ is an even positive integer (e.g., $a = 2, b = e^{-2}, c = 2$),
     $f(1) = (\log b)^a$ can strictly exceed the stated formula.
- **Counterexamples**:
  - `Papers.arxiv_2512_12016.counterexample_max_expabc_gt_exp`
    ([`AnalyticLemmas.lean`](Papers/arxiv_2512_12016/AnalyticLemmas.lean)): At $a = 1$, $b = e^2 \ge 1$, $c = 2$,
    $f(x) \le 2 = f(1)$ for all $x \ge 1$, while
    $2 < \max\{\log(e^2)/2,\; e^4 / (2e)\} = e^3 / 2$.
  - `Papers.arxiv_2512_12016.counterexample_max_expabc_lt_one`
    ([`AnalyticLemmas.lean`](Papers/arxiv_2512_12016/AnalyticLemmas.lean)): At $a = 2$, $b = e^{-2} \in (0, 1)$, $c = 2$,
    $\max\{\log^2(e^{-2})/2,\; e^{-4} (1/e)^2\} = 2 < 4 = f(1)$.
- **Formalization**:
  - `Papers.arxiv_2512_12016.isGreatest_logPowDiv_Ici_one` establishes the exact maximum on
    $[1, \infty)$ for $a > 0$, $b \ge 1$, $c > 0$: $b^c (a/(ce))^a$ if $b \le e^{a/c}$, and
    $\log^a(b)$ if $b > e^{a/c}$.
  - `Papers.arxiv_2512_12016.logPowDiv_le_global` establishes the global upper bound
    $f(x) \le b^c (a/(ce))^a$ whenever $a, b, c, x > 0$ and $bx \ge 1$, which is sufficient for
    every downstream call in Appendix C.1 (where $b = 2$ and $2x \ge 1$).

### 2. Missing Threshold Guard for Unpulled Arms in Appendix C.3, Lemma 20 (`main.tex:1204–1237`)

- **Compiled statement (`main.tex:1204–1215`)**: For any phase $l \ge b$, $u \in [1 : T_l]$, rate
  level $k \in \mathcal{K}_l$, $d \ge 2$, and $M \ge 1$, defining
  $$U_{l,k}(u) = \bar{\mu}_{l,k}(u) + \sqrt{\frac{d \log(M(u+1))}{2(1 \vee N_{l,k}(u))}},$$
  the paper asserts $\mathbb{P}\{\mu_{l,k} > U_{l,k}(u)\} \le M^{-d}(u+1)^{-(d-2)}$.
- **Note**: In the conditioning step on $\{N_{l,k}(u) = 0\}$ (`main.tex:1225`), setting
  $G = 1 \vee N_{l,k}(u) = 1$ in $\sqrt{\frac{d \log(M(u+1))}{2G}}$ gives
  $\sqrt{\frac{d \log(M(u+1))}{2}}$, rather than $\sqrt{d \log(M(u+1))}$ as written in
  `main.tex:1225–1229`. Whenever $d \log(M(u+1)) < 2$ (for example $d = 2$, $u = 1$, and
  $1 \le M < e/2$), the unpulled-arm bonus $\sqrt{\log(2M)}$ is strictly less than $1$. On a
  deterministic unit-capacity channel $C(t) \equiv 1$ with zero arrivals $A(t) \equiv 0$, any arm
  $k \neq K_l(1)$ with $\mu_{l,k} = k / d_l \in (\sqrt{\log(2M)}, 1]$ satisfies $N_{l,k}(1) = 0$
  and $\mu_{l,k} > U_{l,k}(1)$ with probability $1 > M^{-2}$.
- **Counterexample**:
  - `Papers.arxiv_2512_12016.counterexample_good_event_lemma`
    ([`UnknownDrift.lean`](Papers/arxiv_2512_12016/UnknownDrift.lean)): Uses $P = \delta_{()}$, $A(t) \equiv 0$,
    $C(t) \equiv 1$, $\varepsilon = 1/2$ (satisfying Assumptions A1 and A2), $C_{\mathrm{param}} = 9/10$,
    $\delta = 1/10$, $\gamma = 2$, $l = 8 \ge b$, $u = 1 \in [1 : T_l]$, $d = 2$, and $M = 11/10$,
    exhibiting $k \in \mathcal{K}_l$ with
    $M^{-d}(u+1)^{-(d-2)} < \mathbb{P}\{\mu_{l,k} > U_{l,k}(u)\} = 1$.
- **Formalization**:
  - `Papers.arxiv_2512_12016.measureReal_phased_arm_upper_bad_le` restores the sharp threshold
    hypothesis $2 \le d \log(M(u+1))$ (while the symmetric lower-tail bound
    `measureReal_phased_arm_lower_bad_le` holds without this guard since $\mu_{l,k} \ge 0$). In the
    downstream application (Section II.B.3, Lemma 7), $M = T_l^{3/4 - \delta/2}$ and
    $T_l \ge 8$ ensure $2 \le d \log(M(u+1))$ holds automatically.

## Source & Attribution

- **Title**: *Bandit-Based Rate Adaptation for a Single-Server Queue*
- **Author(s)**: Mevan Wijewardena, Kamiar Asgari, Michael J. Neely
- **Copyright**: Copyright © 2026 Mevan Wijewardena, Kamiar Asgari, Michael J. Neely (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12016 (`arXiv:2512.12016v2`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical diagrams & empirical plots**:
  - The converse distribution diagrams (`Figures/CDF_k.png`, `Figures/f_k_plot.png`,
    `Figures/CDF_0.png`, `Figures/f_0_plot.png`) are formalized faithfully via Stieltjes CDF
    functions (`converseCdf0`, `converseCdf`) and their product probability spaces
    (`converseEnvMeasure`) in [`ConverseEnv.lean`](Papers/arxiv_2512_12016/ConverseEnv.lean).
  - Section III.C (Figure 2, `Figures/plot_of_F1.png`, `main.tex:675–681`) presents an
    empirical simulation plot of Algorithm 1 in Environment 1 at `ε = 1/144` and contains no
    mathematical theorem statement; it is outside the mathematical scope.
- **Formalization notes**: Two statement discrepancies identified during formalization
  (Lemma 19 and Lemma 20) are documented in
  `## Formalization Notes`, together with compiling counterexamples under all standing assumptions
  and proved adjusted formulations.

## Module Architecture

| Module | Contents |
| --- | --- |
| [`Papers/arxiv-2512.12016.lean`](Papers/arxiv_2512_12016/) | Public root umbrella re-exporting all 12 submodules |
| [`Defs.lean`](Papers/arxiv_2512_12016/Defs.lean) | Slotted queue evolution, Assumptions A1–A2 (`IsIIDQueueChannel`, `HasCapacitySlack`), Section I lemmas |
| [`PhasedDefs.lean`](Papers/arxiv_2512_12016/PhasedDefs.lean) | Phased uniform-mesh UCB policy (`Algorithms 1–2`) for unknown slack `ε` |
| [`UCB1Defs.lean`](Papers/arxiv_2512_12016/UCB1Defs.lean) | Discrete queueing bandit model (`IsIIDDiscreteBanditQueue`) and UCB1 (`Algorithm 3`) |
| [`Concentration.lean`](Papers/arxiv_2512_12016/Concentration.lean) | Random-count sub-Gaussian tail bound (Appendix A) and predictable-arm Hoeffding supermartingale bounds |
| [`AnalyticLemmas.lean`](Papers/arxiv_2512_12016/AnalyticLemmas.lean) | Binary KL bounds (Appendix B), bounded-step `ℓ^p` inequality, bootstrap lemma, log-power optimization (+ formalization notes), Stage II envelopes |
| [`UnknownDrift.lean`](Papers/arxiv_2512_12016/UnknownDrift.lean) | Phase-counting bounds, intra-phase concentration (+ formalization note), Lyapunov drift, Hölder bonus bounds |
| [`UnknownMain.lean`](Papers/arxiv_2512_12016/UnknownMain.lean) | Unifying phase-level lemma and general `(C, δ)` backlog bounds (`Theorem 1`) |
| [`UnknownOpt.lean`](Papers/arxiv_2512_12016/UnknownOpt.lean) | Refined phase-sum bound and `C = 0.04, δ = 1/6` specialization (`Corollary 2`) |
| [`ConverseEnv.lean`](Papers/arxiv_2512_12016/ConverseEnv.lean) | Converse intervals, Stieltjes CDFs, product spaces for Environments `0..K`, KL divergence bounds |
| [`Converse.lean`](Papers/arxiv_2512_12016/Converse.lean) | Deterministic and randomized `Ω(1 / ε^2)` converse lower bounds (`Theorem 2`) |
| [`KnownStage1.lean`](Papers/arxiv_2512_12016/KnownStage1.lean) | Auxiliary-queue coupling, predictable UCB1 pull-count bound, `Stage I` `O(log H / ω)` bound |
| [`KnownStage2.lean`](Papers/arxiv_2512_12016/KnownStage2.lean) | Quadratic Lyapunov drift (`Stage II`) and uniform `O(log(1 / ε) / ε^2)` bound (`Theorem 3`) |

## Main Formalized Results

All declarations live in `namespace Papers.arxiv_2512_12016`.

| Paper Reference (`main.tex`) | Description | Lean Declaration |
| --- | --- | --- |
| Section II, Lemma 1 (`135–144`) | Deterministic queue upper bound `Q(t) ≤ t - 1` | [`queueBacklog_le_sub_one`](Papers/arxiv_2512_12016/Defs.lean) |
| Section II, Lemma 2 (`145–153`) | One-sided 1-Lipschitz continuity of `g(r)` | [`meanService_sub_le`](Papers/arxiv_2512_12016/Defs.lean) |
| Section II, Lemma 3 (`154–188`) | Grid discretization with non-negative slack | [`exists_grid_rate_slack`](Papers/arxiv_2512_12016/Defs.lean) |
| Section II, Corollary 1 (`191–197`) | Grid discretization with `(γ - 1)/γ · ε` slack | [`exists_grid_rate_pos_slack`](Papers/arxiv_2512_12016/Defs.lean) |
| Section II.A, Theorem 1 Part 1 (`307–314`) | General `(C, δ)` finite-horizon queue bound (`Theorem 1`) | [`phasedQueue_time_avg_le`](Papers/arxiv_2512_12016/UnknownMain.lean) |
| Section II.A, Theorem 1 Part 2 (`315–321`) | General `(C, δ)` `limsup` bound (`Theorem 1`) | [`phasedQueue_limsup_time_avg_le`](Papers/arxiv_2512_12016/UnknownMain.lean) |
| Section II.A, Corollary 2 Part 1 (`327–331`) | Concrete `O(log^(7/2)(1/ε) / ε^3)` bound (`Corollary 2`) | [`phasedQueue_opt_time_avg_le`](Papers/arxiv_2512_12016/UnknownOpt.lean) |
| Section II.A, Corollary 2 Part 2 (`333–338`) | Concrete `limsup ≤ 130 / ε` bound (`Corollary 2`) | [`phasedQueue_opt_limsup_time_avg_le`](Papers/arxiv_2512_12016/UnknownOpt.lean) |
| Section II.B, Lemma 4 (`348–370`) | Cumulative length up to stable phase `b` | [`phaseTimeSum_stablePhase_lt`](Papers/arxiv_2512_12016/UnknownDrift.lean) |
| Section II.B, Lemma 5 (`372–378`) | Unifying finite-horizon expected queue bound | [`sum_phasedQueue_unifying_le`](Papers/arxiv_2512_12016/UnknownMain.lean) |
| Section II.B.3, Lemma 6 (`433–444`) | Sum of phase lengths `T_l^(3/2 - δ)` | [`sum_phaseTimeSum_le`](Papers/arxiv_2512_12016/UnknownDrift.lean) |
| Section II.B.3, Lemma 7 (`453–458`) | High-probability phase good event bound | [`measureReal_compl_phasedGoodEvent_le`](Papers/arxiv_2512_12016/UnknownDrift.lean) |
| Section II.B.3, Lemma 8 & Lemma 9 (`472–493`) | Bad-event & good-event Lyapunov drift bounds | [`phased_drift_bad_event_le`](Papers/arxiv_2512_12016/UnknownDrift.lean), [`phased_drift_good_event_le`](Papers/arxiv_2512_12016/UnknownDrift.lean) |
| Section II.B.3, Lemma 10 (`510–518`) | Telescoping Lyapunov sum across phases | [`sum_phasedQueue_le_of_drift`](Papers/arxiv_2512_12016/UnknownDrift.lean) |
| Section II.B.3, Lemma 11 (`524–530`) | Bounded-step `ℓ^p`-to-`ℓ^1` discrete inequality | [`rpow_sum_rpow_le_of_step_le_one`](Papers/arxiv_2512_12016/AnalyticLemmas.lean) |
| Section II.B.3, Lemma 12 (`531–539`) | Phase UCB bonus `ℓ^q` Hölder bound | [`sum_phased_bonus_rpow_le`](Papers/arxiv_2512_12016/UnknownDrift.lean) |
| Section II.B.3, Lemma 13 (`554–559`) | Bootstrap inequality `X^d ≤ a + b X^(d-1)` | [`rpow_le_of_rpow_le_add_mul`](Papers/arxiv_2512_12016/AnalyticLemmas.lean) |
| Section III.A Claims 1–2, Lemma 14 (`591–625`) | Converse sub-interval geometry & count `K` | [`two_mul_lt_converseInterval_width`](Papers/arxiv_2512_12016/ConverseEnv.lean), [`converseInterval_width_lt_three_mul`](Papers/arxiv_2512_12016/ConverseEnv.lean), [`converseEnvCount_bounds`](Papers/arxiv_2512_12016/ConverseEnv.lean) |
| Section III.B Claim 3 (`646–647`) | Environment `k` service function & slack verification | [`meanService_converseEnvMeasure_le`](Papers/arxiv_2512_12016/ConverseEnv.lean), [`hasCapacitySlack_converseEnvMeasure`](Papers/arxiv_2512_12016/ConverseEnv.lean) |
| Section III.B, Theorem 2 (`664–672`) | `Ω(1 / ε^2)` converse lower bound (`Theorem 2`, det. & rand.) | [`exists_converse_env_deterministic_lower_bound`](Papers/arxiv_2512_12016/Converse.lean), [`exists_converse_env_randomized_lower_bound`](Papers/arxiv_2512_12016/Converse.lean) |
| Section IV, Lemma 15 (`697–714`) | `Stage I` UCB1 queue bound (`O(d log H / ω)`) | [`ucb1Queue_stage1_bound`](Papers/arxiv_2512_12016/KnownStage1.lean), [`ucb1Queue_stage1_opt_bound`](Papers/arxiv_2512_12016/KnownStage1.lean) |
| Section IV, Lemma 16 (`716–732`) | `Stage II` Lyapunov drift UCB1 queue bound | [`ucb1Queue_stage2_bound`](Papers/arxiv_2512_12016/KnownStage2.lean) |
| Section IV.A, Theorem 3 (`748–758`) | Uniform `O(log(1/ε)/ε^2)` known-slack bound (`Theorem 3`) | [`ucb1Queue_known_slack_bound`](Papers/arxiv_2512_12016/KnownStage2.lean) |
| Appendix A, Lemma 17 (`1080–1092`) | Random-count sub-Gaussian concentration | [`measureReal_empMean_ge_le_of_iIndepFun_subgaussian`](Papers/arxiv_2512_12016/Concentration.lean) |
| Appendix B, Lemma 18 (`1095–1111`) | Binary KL monotonicity and quadratic bounds | [`binaryKLDiv_le_sq_div_two_mul`](Papers/arxiv_2512_12016/AnalyticLemmas.lean) |
| Appendix C.1, Lemma 19 (`1115–1117`) | Log-power maximization (+ counterexamples & repair) | [`isGreatest_logPowDiv_Ici_one`](Papers/arxiv_2512_12016/AnalyticLemmas.lean), [`logPowDiv_le_global`](Papers/arxiv_2512_12016/AnalyticLemmas.lean) |
| Appendix C.3, Lemma 20 (`1204–1237`) | Intra-phase UCB tail (+ counterexample & repair) | [`measureReal_phased_arm_upper_bad_le`](Papers/arxiv_2512_12016/UnknownDrift.lean), [`counterexample_good_event_lemma`](Papers/arxiv_2512_12016/UnknownDrift.lean) |
| Appendix D, Lemma 21 & Lemma 22 (`1410–1486`) | KL pull-count difference & Environment `k` service | [`converse_pullCount_diff_le`](Papers/arxiv_2512_12016/Converse.lean), [`converse_sum_meanService_le`](Papers/arxiv_2512_12016/Converse.lean) |
| Appendix E.1, Lemma 23–Lemma 27 (`1580–1873`) | Auxiliary-queue coupling & UCB1 pull-count bound | [`armPolicyQueue_sub_auxQueue_le`](Papers/arxiv_2512_12016/KnownStage1.lean), [`ucb1_expected_pullCount_le`](Papers/arxiv_2512_12016/KnownStage1.lean) |
| Appendix E.2, Lemma 28–Lemma 30 (`1878–2156`) | Stage II per-slot Lyapunov drift & bonus sum | [`ucb1Queue_drift_le_of_le_arms`](Papers/arxiv_2512_12016/KnownStage2.lean), [`ucb1Queue_drift_le_of_gt_arms`](Papers/arxiv_2512_12016/KnownStage2.lean), [`sum_stage2_bonus_sq_le`](Papers/arxiv_2512_12016/KnownStage2.lean) |
| Appendix E.3, Lemma 31 & Lemma 32 (`2294–2425`) | Known-slack Stage II decreasing & log envelopes | [`stage2_log_poly_le`](Papers/arxiv_2512_12016/AnalyticLemmas.lean), [`log_inv_pow_four_div_rpow_le`](Papers/arxiv_2512_12016/AnalyticLemmas.lean) |
