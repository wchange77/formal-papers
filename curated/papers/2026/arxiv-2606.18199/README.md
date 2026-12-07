# Conformal Prediction Intervals with Tail-Specific Guarantees

Lean 4 formalization of *Conformal Prediction Intervals with Tail-Specific Guarantees* (`arXiv:2606.18199`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in the compiled source `main.tex` (`arXiv:2606.18199`, 2026-06-16), together with compiling Lean 4 counterexamples and amended theorem statements.

---

### 1. Section 3 Remark: Two-Sided CQR Score vs. Maximum of Truncated One-Sided Scores

- **Source location**: Section 3, Remark (lines 513–533 of `main.tex`), together with the two-sided CQR score definition in Table 1 and Appendix A (lines 1746–1752).
- **Note**: The remark writes
  $$s^{\mathrm{q}}(x,y) = \max\bigl\{s^{\mathrm{q,L}}(x,y),\, s^{\mathrm{q,U}}(x,y)\bigr\} = \max\bigl\{\max\{\hat{q}_{\alpha,n_t}(x)-y, 0\},\, \max\{y-\hat{q}_{1-\alpha,n_t}(x), 0\}\bigr\},$$
  where $s^{\mathrm{q}}(x,y) = \max\{\hat{q}_{\alpha,n_t}(x)-y,\, y-\hat{q}_{1-\alpha,n_t}(x)\}$ is the signed two-sided CQR score of Table 1 and Appendix A. Whenever $\hat{q}_{\alpha,n_t}(x) < y < \hat{q}_{1-\alpha,n_t}(x)$, the left-hand side is strictly negative, whereas the truncated right-hand side equals $0$.
- **Lean counterexample**:
  - `Papers.arxiv_2606_18199.twoSidedQuantileScore_lt_max_trunc_of_mem_Ioo` and `Papers.arxiv_2606_18199.exists_twoSidedQuantileScore_lt_max_trunc` in [`Scores.lean`](Papers/arxiv_2606_18199/Scores.lean) (e.g., $\hat{q}_{\alpha}(x) = 0$, $\hat{q}_{1-\alpha}(x) = 2$, $y = 1$ gives $s^{\mathrm{q}}(x,y) = -1 < 0 = \max\{s^{\mathrm{q,L}}(x,y), s^{\mathrm{q,U}}(x,y)\}$).
- **Amended statements**:
  - Taking the positive part of $s^{\mathrm{q}}$ yields an exact unconditional identity:
    `Papers.arxiv_2606_18199.max_twoSidedQuantileScore_zero_eq_max_trunc` in [`Scores.lean`](Papers/arxiv_2606_18199/Scores.lean), proving $\max\{s^{\mathrm{q}}(x,y), 0\} = \max\{s^{\mathrm{q,L}}(x,y), s^{\mathrm{q,U}}(x,y)\}$ for all $x, y$.
  - Without the outer positive part, the unmodified equality holds when $\hat{q}_{1-\alpha}(x) \le \hat{q}_{\alpha}(x)$:
    `Papers.arxiv_2606_18199.twoSidedQuantileScore_eq_max_trunc_of_le` in [`Scores.lean`](Papers/arxiv_2606_18199/Scores.lean).
  - The limiting one-sided reductions as $\hat{q}_{\alpha}(x) \to -\infty$ and $\hat{q}_{1-\alpha}(x) \to +\infty$ hold verbatim for the truncated maximum:
    `Papers.arxiv_2606_18199.tendsto_max_trunc_atBot` and `Papers.arxiv_2606_18199.tendsto_max_trunc_atTop` in [`Scores.lean`](Papers/arxiv_2606_18199/Scores.lean).

---

### 2. Proposition 4(1) (Section 4.2) and Proposition 8(1) (Appendix C): Vacuous Grid-Ratio Index Range $1 < j < k$

- **Source location**: Section 4.2, Proposition 4(1) (lines 926–956 of `main.tex`) and Appendix C, Proposition 8(1) (lines 2801–2831).
- **Note**: The candidate learning-rate grid $\gamma^-_1 < \gamma^-_2 < \dots < \gamma^-_k$ is assumed to satisfy $\gamma^-_{j+1}/\gamma^-_j \le 2$ for $1 < j < k$ instead of $1 \le j < k$. For $k = 2$, the condition $1 < j < 2$ is vacuous, imposing no bound on $\gamma^-_2 / \gamma^-_1$. Consequently, $\gamma^-_1$ can be taken arbitrarily small relative to $\gamma^-_2$, violating the stated dynamic-regret bound even under constant $\alpha^{*,-}_i = 0$ and deterministic pinned $\beta^-_i = 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2606_18199.prop4_vacuous_grid_ratio_counterexample` in [`ShortTermRegret.lean`](Papers/arxiv_2606_18199/ShortTermRegret.lean) constructs an explicit 2-expert DtACI instance with $\alpha = 1/2$, $\gamma = (1/2000000, 2)$, $\alpha_0 = (1/2, 1/2)$, $w_0 = (1, 1)$, $|I| = 10^6$, $Q_t(x) = \mathrm{clamp}_{[0,1]}(x)$, $s_t = 1$, $\alpha^*_t = 0$, and optimal $\eta_0 \ge 0$ satisfying every stated assumption including the $1 < j < 2$ ratio condition, for which the average dynamic regret is at least $1/8$ while the stated upper bound is strictly smaller than $1/200 + 36/1000 = 41/1000$.
- **Amended statements**:
  - Requiring $\gamma^-_{j+1}/\gamma^-_j \le 2$ for all adjacent grid indices $1 \le j < k$ repairs the dynamic regret bound:
    `Papers.arxiv_2606_18199.dtaci_onesided_dynamic_regret_le`, `Papers.arxiv_2606_18199.dtaci_onesided_dynamic_regret_log_le`, and `Papers.arxiv_2606_18199.dtaciMeanLevel_dynamic_regret_le` in [`ShortTermRegret.lean`](Papers/arxiv_2606_18199/ShortTermRegret.lean).

---

### 3. Proposition 4(2) (Section 4.2) and Proposition 8(2) (Appendix C): Unclipped Quadratic-Excess Constant on $[-\gamma_{\max}^-, 1 + \gamma_{\max}^-]$

- **Source location**: Section 4.2, Proposition 4(2) (lines 958–972 of `main.tex`) and Appendix C, Proposition 8(2) (lines 2833–2847).
- **Note**: The proof applies the one-sided quadratic excess lower bound
  $$\mathbb{E}[\ell(\beta^-, \tau^-)] - \mathbb{E}[\ell(\beta^-, \alpha^{\star,-})] \ge \frac{p_-}{2}(\tau^- - \alpha^{\star,-})^2$$
  to the unclipped DtACI adaptive levels $\alpha_i^- \in [-\gamma^-_{\max}, 1 + \gamma^-_{\max}]$ to deduce the finite-sample one-sided MSE bound with constant $p_- / 2$. However, when $\beta^-$ is supported on $[0, 1]$ and $\tau^- < 0$ (or $\tau^- > 1$), the pinball loss excess grows only linearly as $|\tau^-|$ rather than quadratically, so the inequality with constant $p_- / 2$ fails outside $[0, 1]$.
- **Amended statements**:
  Two complementary repairs are formalized in [`ShortTerm.lean`](Papers/arxiv_2606_18199/ShortTerm.lean):
  1. **Unit-interval clipping (`clipUnitLevel`)**: Projecting DtACI levels via $\mathrm{clipUnitLevel}(\tau) = \min(\max(\tau, 0), 1)$ leaves all conformal quantiles and prediction sets unchanged (`Papers.arxiv_2606_18199.conformalQuantile_clipUnitLevel_eq`, `Papers.arxiv_2606_18199.onlineConformalSet_clipUnitLevel_eq`) and does not increase pinball loss (`Papers.arxiv_2606_18199.pinballLoss_clipUnitLevel_le`), so the exact constant $p_- / 2$ holds verbatim for the clipped trajectory:
     `Papers.arxiv_2606_18199.dtaci_onesided_mse_bound_clipped` and `Papers.arxiv_2606_18199.dtaci_onesided_mse_bound_clipped_onlineConformalSet`.
  2. **Unclipped trajectory with explicit constant on $[-\gamma^-_{\max}, 1 + \gamma^-_{\max}]$**: Without clipping, the quadratic excess lower bound holds on $[-\gamma^-_{\max}, 1 + \gamma^-_{\max}]$ with the smaller constant
     $$c_- = \min\!\left\{\frac{p_-}{4},\; \frac{\min\{\alpha^-, 1 - \alpha^-\}}{2\max\{\gamma^-_{\max}, 1\}}\right\} > 0$$
     (for $\alpha^- \in (0, 1)$), yielding the unclipped one-sided MSE bound `Papers.arxiv_2606_18199.dtaci_onesided_mse_bound_unclipped`.

---

### 4. Theorem 4.4 (Section 4.2) and Theorem C.4 (Appendix C): Unclipped Quadratic-Excess Constant on $[-\gamma_{\max}^\pm, 1 + \gamma_{\max}^\pm]$

- **Source location**: Section 4.2, Theorem 4.4 (lines 977–1025 of `main.tex`) and Appendix C, Theorem C.4 (lines 2850–3020).
- **Note**: Extending Proposition 4(2) to the two-sided intersection setting, the proof applies the quadratic excess lower bound with constant $p_\pm / 2$ to the unclipped DtACI adaptive levels $\alpha_i^\pm \in [-\gamma^\pm_{\max}, 1 + \gamma^\pm_{\max}]$ to deduce the pointwise and averaged total-level MSE bounds with constant $4 / p_{\min}$. As in Proposition 4(2), when $\beta^\pm$ is supported on $[0, 1]$ and $\tau^\pm$ steps outside $[0, 1]$ (which can occur already at $t = 1$), the inequality with constant $4 / p_{\min}$ can fail.
- **Lean counterexample**:
  - `Papers.arxiv_2606_18199.thm4_4_unclipped_pinball_counterexample` in [`ShortTermRegret.lean`](Papers/arxiv_2606_18199/ShortTermRegret.lean) exhibits a 3-expert DtACI instance with $\beta^\pm \sim \mathrm{Unif}([0,1])$ (density $p^\pm \equiv 1$ on $[0,1]$, $p_{\min} = 1$), $\alpha = \alpha^\star = 1/10$, $\gamma = (1/2, 1, 2)$, $\alpha_0 = (1/10, 1/10, 1/10)$, $w_0 = (1, 1, 1)$, $\sigma = 1/4$, $\eta = 1$, $Q_t(x) = \mathrm{clamp}_{[0,1]}(x)$, and $s_t = 1$. At $t = 1$, every expert level satisfies $\alpha_1^{j} \le -7/20$ (so $\bar{\alpha}_1 \le -7/20$), and $(4 / p_{\min})(G_1^- + G_1^+) < (\alpha_1^{\mathrm{tot}} - \alpha_1^{*,\mathrm{tot}})^2$ for both the aggregated mean level and every pair of expert levels.
- **Amended statements**:
  Two complementary repairs are formalized:
  1. **Unit-interval clipping (`clipUnitLevel`)**: Clipping levels via `clipUnitLevel` preserves all conformal quantiles and intersection intervals (`Papers.arxiv_2606_18199.onlineIntersectionSet_clipUnitLevel_eq`) and preserves the exact constant $4 / p_{\min}$:
     `Papers.arxiv_2606_18199.pinball_to_total_alpha_sq_le_clipped` in [`ShortTermRegret.lean`](Papers/arxiv_2606_18199/ShortTermRegret.lean), `Papers.arxiv_2606_18199.dtaci_total_mse_bound_clipped` in [`ShortTerm.lean`](Papers/arxiv_2606_18199/ShortTerm.lean), and `Papers.arxiv_2606_18199.dtaci_total_local_coverage_le_of_lipschitz` and `Papers.arxiv_2606_18199.dtaci_onlineIntersectionSet_local_coverage_le_of_lipschitz` in [`LocalCoverage.lean`](Papers/arxiv_2606_18199/LocalCoverage.lean).
  2. **Unclipped trajectory with explicit constant on $[-\gamma^\pm_{\max}, 1 + \gamma^\pm_{\max}]$**: Without clipping, the total-level bounds hold on $[-\gamma^\pm_{\max}, 1 + \gamma^\pm_{\max}]$ with $2 / c_{\min}$ in place of $4 / p_{\min}$ (where $c_{\min} = \min\{c_-, c_+\}$):
     `Papers.arxiv_2606_18199.pinball_to_total_alpha_sq_le_unclipped` in [`ShortTermRegret.lean`](Papers/arxiv_2606_18199/ShortTermRegret.lean) and `Papers.arxiv_2606_18199.dtaci_total_mse_bound_unclipped` in [`ShortTerm.lean`](Papers/arxiv_2606_18199/ShortTerm.lean).

## Source & Attribution

- **Title**: Conformal Prediction Intervals with Tail-Specific Guarantees
- **Authors**: Simone Cuonzo (MEMOTEF Department, Sapienza University of Rome) and Nina Deliu (MEMOTEF Department, Sapienza University of Rome; MRC--Biostatistics Unit, University of Cambridge)
- **Copyright**: Copyright © 2026 the authors (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2606.18199v1 (`arXiv:2606.18199v1`, 2026-06-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is licensed and provided without warranties of any kind (see Section 5 of the CC BY 4.0 legalcode at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2606.18199.lean` and `Papers/arxiv-2606.18199/*.lean`) and companion documentation (`README.md`) are an AI-generated adaptation translated and formalized from the source preprint, including repaired formulations and compiling counterexamples for three statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**:
  - **Sections 2–3 & Appendix A**: Tail-specific vs. global marginal coverage, two-sided and one-sided conformity score families (residual, standardized residual, truncated quantile, and signed quantile), intersection prediction intervals, convexity/quasiconvexity, ray/interval characterizations across finite and extreme quantile regimes, and the truncated-vs-signed CQR analysis.
  - **Section 4.1, Appendix C & Appendix E.1**: Finite-sample exchangeable one-sided validity bounds and intersection interval coverage bounds (both fixed-predictor `(Ω, P)` and random-predictor `(Θ × Ω, μ.prod P)` formulations), plus a constructive witness of tie-induced overcoverage for truncated CQR and an asymmetric non-vacuity witness.
  - **Section 4.2, Appendix B & Appendix C**: Long-term non-exchangeable ACI and DtACI tail-specific and intersection coverage guarantees, deterministic expert aggregation, short-term dynamic regret bounds, pointwise total quadratic-excess bounds, stochastic-process finite-sample MSE bounds (for both `[0, 1]`-clipped and unclipped DtACI levels), and Lipschitz local conditional coverage control.
  - **Section 6**: Conditional and marginal Value-at-Risk (`Measure.quantile`), GARCH(1,1)-$t$ location-scale quantile scaling, conformal VaR estimators across all four one-sided score families, finite-sample exchangeable and online adaptive ACI/DtACI VaR exceedance bounds, and a constructive separation witness comparing classical two-sided conformal prediction against tail-calibrated intersection intervals.
- **Outside scope**: The empirical Monte Carlo simulation studies in Section 5 / Appendix D and the historical ETF backtests (SPY, TQQQ, XLE) in Section 6 / Appendix E.2 are numerical experiments and are not formalized.

## Module Structure

| File | Source Sections | Summary of Formalized Content |
|:--- |:--- |:--- |
| [`../arxiv-2606.18199.lean`](Papers/arxiv_2606_18199/) | Umbrella | Re-exports all seven leaf modules below. |
| [`Scores.lean`](Papers/arxiv_2606_18199/Scores.lean) | Sec. 2.1–2.2, Sec. 3, App. A | Tail-vs-marginal inequality, conformity score families, intersection intervals, ray/interval identities, and truncated-vs-signed CQR remark. |
| [`Exchangeable.lean`](Papers/arxiv_2606_18199/Exchangeable.lean) | Sec. 4.1, App. C, App. E.1 | Measurability, finite-sample one-sided and intersection coverage bounds, tie-overcoverage witness, and asymmetric non-vacuity witness. |
| [`Adaptive.lean`](Papers/arxiv_2606_18199/Adaptive.lean) | Sec. 4.2 (long-term), App. B–C | ACI and DtACI boundedness, long-term average tail and total miscoverage bounds, deterministic aggregation, and convergence witnesses. |
| [`ShortTermRegret.lean`](Papers/arxiv_2606_18199/ShortTermRegret.lean) | Sec. 4.2 (short-term), App. C | `[0, 1]` level clipping, repaired one-sided DtACI dynamic regret, total quadratic-excess inequalities, optimal fixed-point `η₀`, and formalization notes counterexamples. |
| [`ShortTerm.lean`](Papers/arxiv_2606_18199/ShortTerm.lean) | Sec. 4.2 (short-term), App. C | Stochastic-process one-sided and total-level DtACI MSE bounds (clipped and unclipped) and one-sided conditional-coverage bridges. |
| [`LocalCoverage.lean`](Papers/arxiv_2606_18199/LocalCoverage.lean) | Sec. 4.2 (short-term), App. C | Two-sided intersection conditional-coverage bridges, Lipschitz local conditional coverage bounds, and joint non-vacuity witness. |
| [`Applications.lean`](Papers/arxiv_2606_18199/Applications.lean) | Sec. 6 | Conditional/marginal VaR, location-scale quantile scaling, conformal VaR estimators, finite-sample and adaptive exceedance control, and separation witness. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_18199'
```
