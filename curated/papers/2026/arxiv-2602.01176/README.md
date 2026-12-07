# When Does Cheap Physics Help? Gated Multi-Fidelity Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees

Lean 4 formalization of Olaf Yunus Laitinen Imanov, Rana Irem Turhan, and Isgandar Jafarli, *When Does Cheap Physics Help? Gated Multi-Fidelity Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees* (`arXiv:2602.01176v1`).

## Source & Attribution

- **Title**: *When Does Cheap Physics Help? Gated Multi-Fidelity Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees*
- **Author(s)**: Olaf Yunus Laitinen Imanov, Rana Irem Turhan, Isgandar Jafarli
- **Copyright**: Copyright © 2026 Olaf Yunus Laitinen Imanov, Rana Irem Turhan, Isgandar Jafarli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01176 (`arXiv:2602.01176v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, and corollaries in `main.tex` (`arXiv:2602.01176v1`) are formalized in namespace `Papers.arxiv_2602_01176` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Gated multi-fidelity surrogate architecture (Section 5, Eqs. (5)–(6))**: logistic gate `Real.sigmoid` $\in (0, 1)$, gated field $u(z) = a(z)\rho(z)\hat u_{\mathrm{LF}}(z) + \delta(h(z))$, parameterized GaMF-PINN surrogate `gamfModel`, multi-fidelity PINN training loss `gamfLoss`, and special-case reductions to high-fidelity-only ($a \equiv 0$, as well as the $a = \mathrm{sigmoid}(t) \to 0$ limit as $t \to -\infty$), additive residual ($a \equiv \rho \equiv 1$), and linear-plus-nonlinear ($a\rho = c$) models.
- **Fixed-design RKHS kernel ridge regression risk (Theorem 4.1, Eq. (2))**: representer theorem (`krrEstimator_eq_sum_kerFun`, `krrEstimator_isLeast`, `krrEstimator_unique` on `RKHS.krrEstimator`), exact bias-variance decomposition $R_N(f, \lambda) = \frac{\lambda^2}{N}\|(K + \lambda I)^{-1}F\|^2 + \frac{\sigma^2}{N}\mathrm{df}(\lambda)$, spectral bias upper bound $R_N(f, \lambda) \le \frac{\lambda}{4}\|f\|_{\mathcal{H}}^2 + \frac{\sigma^2}{N}\mathrm{df}(\lambda)$, and specialization to direct ($f = u_{\mathrm{HF}}$) and residual ($f = u_{\mathrm{HF}} - u_{\mathrm{LF}}$) learners.
- **High-fidelity sample-complexity savings (Corollary 4.2, Eqs. (3)–(4))**: global optimality of $\lambda^\star = (\gamma b / A)^{1/(1+\gamma)}$ via weighted AM-GM, sample-complexity bound $N(\varepsilon; f) = C_\gamma \sigma^2 \|f\|_{\mathcal{H}}^{2\gamma} \varepsilon^{-(1+\gamma)}$, risk guarantee $R_N(f, \lambda^\star(N)) \le \varepsilon$ for $N \ge N(\varepsilon; f)$ when $\lambda^\star(N) \in (0, 1]$ (including the residual learner $u_{\mathrm{LF}} + \hat\delta_{\lambda^\star(N)}$), and savings ratio $N(\varepsilon; \delta) / N(\varepsilon; u_{\mathrm{HF}}) = \kappa^{2\gamma}$.
- **Validation model selection (Proposition 4.3)**: finite-sample Hoeffding concentration and union bound showing $R(\hat u_{\hat j}) \le \min_{1 \le j \le J} R(\hat u_j) + B\sqrt{2\log(2J/\eta)/n_v}$ with probability at least $1 - \eta$.
- **Function-level split-conformal coverage (Section 5.1, Theorem 5.1, Eq. (7))**: finite-sample lower bound $\ge 1 - \alpha$ for exchangeable parameter draws (both conditional on fixed $(m, s)$ and unconditional over independent random training data $D$, as well as i.i.d. specializations) and upper bound $\le 1 - \alpha + 1/(n+1)$ when scores are almost surely distinct, holding simultaneously over all evaluation grid points $x \in \mathcal{G}$.
- **Joint-hypothesis non-vacuity witnesses**: unconditional, non-degenerate witnesses (`nonvacuity_thm_krr`, `nonvacuity_cor_savings`, `nonvacuity_prop_select`, `nonvacuity_thm_conformal`) verifying all joint hypotheses of every headline theorem on canonical `Mathlib` and `PaperLib` carriers.

Sections 6–7 and Appendices B–C of `arXiv:2602.01176v1` present empirical PDE solver benchmarks (`MFPDE-Bench`) and neural-network training evaluations.

## Module Map

- `Papers/arxiv_2602_01176.lean`: root re-export module for `Papers.arxiv_2602_01176`.
- `Papers/arxiv_2602_01176/Defs.lean`: core definitions and `@[simp]` / definitional APIs for the gated architecture (`gamfField`, `gamfModel`, `gamfLoss`), RKHS KRR risk (`rkhsGramMatrix`, `rkhsScaledKernel`, `effectiveDim`, `fixedDesignRisk`), sample-complexity bounds (`savingsPrefactor`, `sampleBound`, `optimalLambda`, `complexityRatio`), empirical validation risk (`empiricalRisk`, `selectionSlack`), and split-conformal prediction bands (`fieldScore`, `conformalBand`).
- `Papers/arxiv_2602_01176/KernelRidgeRisk.lean`: representer theorem, exact fixed-design risk identity, spectral bias bound, and direct/residual risk bounds (Theorem 4.1).
- `Papers/arxiv_2602_01176/SampleSavings.lean`: optimal regularization analysis, wired fixed-design risk bounds, and sample-complexity savings ratio (Corollary 4.2).
- `Papers/arxiv_2602_01176/ValidationSelection.lean`: Hoeffding deviation bounds and validation selection excess-risk guarantees (Proposition 4.3).
- `Papers/arxiv_2602_01176/ConformalCoverage.lean`: conditional, unconditional (random training data), and i.i.d. simultaneous grid-level conformal coverage bounds (Theorem 5.1).
- `Papers/arxiv_2602_01176/NonVacuity.lean`: unconditional non-degenerate joint-hypothesis witnesses for all four headline theorems.

## Theorem Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 5, Eqs. (5)–(6) | `gamfField`, `gamfModel`, `gamfModel_gate_mem_Ioo`, `gamfField_zero_gate`, `gamfField_unit_gate_scale`, `gamfField_const_product`, `gamfField_tendsto_hfOnly`, `gamfLoss`, `gamfLoss_nonneg` |
| Theorem 4.1, Eq. (2) | `krrEstimator_eq_sum_kerFun`, `krrEstimator_isLeast`, `krrEstimator_unique`, `thm_krr_exact`, `thm_krr_bias_bound`, `thm_krr`, `thm_krr_direct`, `thm_krr_residual`, `thm_krr_residual_learner`, `nonvacuity_thm_krr` |
| Corollary 4.2, Eqs. (3)–(4) | `optimalLambda_min`, `optimal_bound_eq_eps`, `cor_savings_bound`, `cor_savings_bound_opt`, `cor_savings_fixedDesignRisk`, `cor_savings_residual_risk`, `cor_savings_ratio`, `cor_savings_lt_one_iff`, `cor_savings_gt_one_iff`, `nonvacuity_cor_savings` |
| Proposition 4.3 | `measureReal_empiricalRisk_sub_ge_le`, `measureReal_abs_empiricalRisk_sub_ge_le`, `prop_select`, `prop_select_models`, `nonvacuity_prop_select` |
| Theorem 5.1, Eq. (7) | `mem_conformalBand_forall_iff`, `thm_conformal_lower`, `thm_conformal_upper`, `thm_conformal_lower_of_indep`, `thm_conformal_upper_of_indep`, `thm_conformal_lower_of_iid`, `thm_conformal_upper_of_iid`, `nonvacuity_thm_conformal` |

## Formalization Notes

None.
