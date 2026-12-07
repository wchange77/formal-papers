# Formalization of `arXiv:2410.05567v1`

Lean 4 formalization of *With random regressors, least squares inference is robust to correlated errors with unknown correlation structure* (`arXiv:2410.05567v1`) under **Standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *With random regressors, least squares inference is robust to correlated errors with unknown correlation structure*
- **Author(s)**: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan Wang
- **Copyright**: Copyright © 2024 Zifeng Zhang, Peng Ding, Wen Zhou, Haonan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05567 (`arXiv:2410.05567v1`, version `arXiv:2410.05567v1`, 2024-10-07); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All mathematical definitions, Assumption 1 (`RegularityConditions`) and its structural consequences, exact finite-sample algebraic decompositions for both studentized $T_j$ (`olsTStat_eq_decomp`, `beta_div_olsStdErr_eq_decomp`) and oracle $T_j'$ (`olsTrueTStat_eq_decomp`, `olsTrueTStat_eq_sqrt_olsSigmaHatSq_div_mul_olsTStat`), Remark 2.1 single-cluster Liang–Zeger covariance degeneracy (`singleClusterLiangZegerCov_eq_zero`) and breakdown of asymptotic normality for $T_j'$ (`not_tendstoInDistribution_olsTrueTStat_of_rademacher_exchangeable`), Orlicz $\psi_2/\psi_1$ and matrix concentration bounds (Lemmas S.5–S.10), self-normalized error sub-Gaussian tail and $\psi_2$-norm bounds (Lemma A.1, `eLuxemburgNorm_two_selfNormErrorVec_le`, Lemmas S.12–S.14), quadratic error asymptotics (Lemma A.2(a)–(b), Lemmas S.3–S.4), the uniform Berry–Esseen theorem and asymptotic standard normality corollary for $T_j$ (Theorem 2.1, Remark 2.2, Lemma S.18), the uniform local power approximation theorem (Theorem 3.1, Lemmas S.11, S.19–S.22), block-diagonal and equicorrelated Gaussian power approximations (Corollary S.1, Corollary 3.1, Lemmas S.15–S.17), small-/large-signal power comparisons (Lemma S.23), and the fixed-regressor non-robustness benchmark (`FixedRegressorCounterexample.lean`). Empirical Monte Carlo plots in Figures 1–3 and 6–9 are numerical illustrations rather than mathematical statements.
- **End-to-end correlated nonvacuity witnesses**: `nonvacuity_regularityConditions_correlated`, `nonvacuity_coverage_berryEsseen_correlated`, `nonvacuity_exchangeable_power_correlated`, and `nonvacuity_blockDiag_exchangeable_power` instantiate Assumption 1, Theorem 2.1, Section 2 / Remark 2.1, Theorem 3.1, Corollary 3.1, and two-block Corollary S.1 on concrete `[Nontrivial]` Rademacher-regressor and correlated Gaussian-error models ($V_n \neq I_n$) with zero `sorry`.
- **Source statement discrepancies**: Three minor statement slips in `arXiv:2410.05567v1` (`ArxivVersionFinal.tex`, `\end{document}` at line 3270) are paired with shared-carrier Lean counterexamples (`counterexample_*`) and sharp repaired theorems in [`## Formalization Notes`](#formalization-notes).

## Module Overview

The umbrella module [`Papers/arxiv_2410_05567.lean`](Papers/arxiv_2410_05567/) exports 16 submodules inside `namespace Papers.arxiv_2410_05567`:

| Module | Contents |
| :--- | :--- |
| [`LinearRegression.lean`](Papers/arxiv_2410_05567/LinearRegression.lean) | OLS carriers (`olsTStat`, `olsTrueTStat`, `olsTestStat`), Remark 2.1 `singleClusterLiangZegerCov_eq_zero`, `exchangeableCorrMatrix`, `blockDiagCorrMatrix`, `localPower`, and Assumption 1 (`RegularityConditions`) |
| [`SubgaussianConcentration.lean`](Papers/arxiv_2410_05567/SubgaussianConcentration.lean) | Orlicz $\psi_2/\psi_1$ bridges, third-moment control, and Lemmas S.5–S.7 |
| [`RegressionDecomposition.lean`](Papers/arxiv_2410_05567/RegressionDecomposition.lean) | Whitening identities, equations `(S.22)`–`(S.23)`, oracle decomposition `olsTrueTStat_eq_decomp`, `exists_unitDiag_regularityConditions_witness`, and `nonvacuity_regularityConditions_correlated` |
| [`FixedRegressorCounterexample.lean`](Papers/arxiv_2410_05567/FixedRegressorCounterexample.lean) | Section 1 / Section 4 fixed-regressor failure benchmark (`fixedOneDesign`), finite-sample laws, and `exists_fixedRegressorCounterexample_witness` |
| [`SubgaussianMatrix.lean`](Papers/arxiv_2410_05567/SubgaussianMatrix.lean) | Lemma S.8 (`singularValues_concentration_of_indepRows`, `singularValues_concentration_of_indepEntries`, plus `counterexample_unrestricted_vector_psi2`), Lemma S.9, and Lemma S.10 |
| [`SelfNormalized.lean`](Papers/arxiv_2410_05567/SelfNormalized.lean) | Lemma A.1, Lemmas S.12–S.14, and Lemma A.2(a) |
| [`QuadraticAsymptotics.lean`](Papers/arxiv_2410_05567/QuadraticAsymptotics.lean) | Repaired Lemma S.3 (`lyapunov_triangular_clt`, plus `counterexample_lyapunov_lim_lt_top`), Lemma S.4, and Lemma A.2(b) |
| [`BerryEsseenTools.lean`](Papers/arxiv_2410_05567/BerryEsseenTools.lean) | Lemma S.18 decomposition, coordinate $\psi_2$-norm bound `eLuxemburgNorm_two_selfNormErrorVec_le`, joint measurability, Fubini decoupling, and third-moment control |
| [`SpectralEventBounds.lean`](Papers/arxiv_2410_05567/SpectralEventBounds.lean) | Good-$Z$ spectral event algebra and complement probability bounds |
| [`Coverage.lean`](Papers/arxiv_2410_05567/Coverage.lean) | Theorem 2.1 (`coverage_berryEsseen_bound`), Remark 2.2 CLT corollaries (`tendstoInDistribution_olsTStat_of_rate`, `tendstoInDistribution_olsTStat_of_minEigenvalue_ge`), Section 2 oracle $T_j'$ breakdown (`not_tendstoInDistribution_olsTrueTStat_of_rademacher_exchangeable`), and `nonvacuity_coverage_berryEsseen_correlated` |
| [`PowerTools.lean`](Papers/arxiv_2410_05567/PowerTools.lean) | Lemma S.11 (`gaussian_mills_bounds`), `propWEvent` bounds, and Lemma S.19 (`power_framework_bound`) |
| [`PowerCondBounds.lean`](Papers/arxiv_2410_05567/PowerCondBounds.lean) | Lemmas S.20–S.22 conditional bounds on $\mathcal{E}_{\mathrm{prop}}$ |
| [`Power.lean`](Papers/arxiv_2410_05567/Power.lean) | Theorem 3.1 (`power_approx_bound`) |
| [`BlockExchangeableConcentration.lean`](Papers/arxiv_2410_05567/BlockExchangeableConcentration.lean) | Lemmas S.15–S.17 block-diagonal Gaussian concentration and expectation bounds |
| [`BlockExchangeablePower.lean`](Papers/arxiv_2410_05567/BlockExchangeablePower.lean) | Block-diagonal spectral lower bound, `localPower_blockDiag_sub_le`, Corollary S.1, Corollary 3.1, `nonvacuity_exchangeable_power_correlated`, and `nonvacuity_blockDiag_exchangeable_power` |
| [`PowerComparison.lean`](Papers/arxiv_2410_05567/PowerComparison.lean) | Repaired Lemma S.23(1) (`exchangeablePowerDiff_pos_of_small_signal`, plus `counterexample_lemmaS23_part1`) and Lemma S.23(2)–(3) |

## Source-to-Lean Correspondence

All line numbers refer to `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`).

| Source Item | Labels / Lines | Primary Lean Declaration(s) |
| :--- | :--- | :--- |
| Orlicz $\psi_2$-norm definition | L623, L1362 | `orliczPsiNorm_two_eq_sInf_integral` |
| Assumption 1 (Regularity conditions) | `\label{assumption::regularity-conditions}`, L626–648 | `RegularityConditions`, `d_lt`, `var_eps_eq`, `sq_sigma_mem_Icc`, `diag_V_le`, `nonvacuity_regularityConditions_correlated` |
| Theorem 2.1 & Remark 2.2 ($T_j$ Berry–Esseen & CLT) | `\label{Thm: subG coverage prob}`, L676–692, L760–766 | `coverage_berryEsseen_bound`, `tendstoInDistribution_olsTStat_of_rate`, `tendstoInDistribution_olsTStat_of_minEigenvalue_ge`, `nonvacuity_coverage_berryEsseen_correlated` |
| Section 2 & Remark 2.1 ($T_j'$ failure & single-cluster Liang–Zeger) | `\label{remark::single-cluster}`, L698–706, L755–758 | `olsTrueTStat_eq_decomp`, `not_tendstoInDistribution_olsTrueTStat_of_rademacher_exchangeable`, `singleClusterLiangZegerCov_eq_zero` |
| Theorem 3.1 (Local power approximation) | `\label{theorem: power}`, L788–806 | `power_approx_bound` |
| Corollary 3.1 (Exchangeable Gaussian power) | `\label{corollary: power pihat_G(h,rho)}`, L1013–1032 | `exchangeable_power_approx`, `nonvacuity_exchangeable_power_correlated` |
| Fixed-regressor failure benchmark | L516–533, `\label{discussion}` L1076 | `hasLaw_olsEstimate_sub_fixedOneDesign`, `integral_sq_olsStdErr_fixedOneDesign`, `tendsto_olsStdErr_fixedOneDesign_in_prob`, `not_tendstoInDistribution_olsTStat_fixedOneDesign`, `exists_fixedRegressorCounterexample_witness` |
| Lemma A.1 ($v_i$ sub-Gaussian tail & $\psi_2$-norm) | `\label{lemma: self-normlz epsilon sub-G property}`, L1146–1164 | `prob_sqrt_card_abs_selfNormErrorVec_ge`, `eLuxemburgNorm_two_selfNormErrorVec_le` |
| Lemma A.2(a) ($\delta \to^P 1$, $\iota < 1$) | `\label{lemma: non stable for non standardized epsilon}`, L1172–1174 | `tendstoInProb_errorQuadStat_one`, `tendstoInProb_errorQuadStat_one_of_isTheta` |
| Lemma A.2(b) ($\delta$ spike limit, $\iota = 1$) | `\label{lemma: non stable for non standardized epsilon}`, L1175–1183 | `tendstoInDistribution_errorQuadStat_of_eig`, `RegularityConditions.tendstoInDistribution_errorQuadStat_of_eig` |
| Lemma S.3 / A.3 (Lyapunov triangular CLT) | `\label{lemma: Lyapounov triangle CLT}`, L1680–1688 | `lyapunov_triangular_clt`, `counterexample_lyapunov_lim_lt_top` |
| Lemma S.4 / A.4 (Cramér–Wold theorem) | `\label{lemma: Cramer-Wold Theorem}`, L1690–1694 | `cramerWold_euclideanSpace` |
| Lemma S.5 / A.5 (Sum of sub-Gaussians) | `\label{lemma: sum of indep sub-Gaussians}`, L1700–1708 | `eLuxemburgNorm_expPowerYoung_two_sum_le_of_iIndepFun`, `orliczPsiNorm_two_sum_sq_le_of_iIndepFun_orlicz` |
| Lemma S.6 / A.6 (Bernstein's inequality) | `\label{lemma: Bernstein's inequality}`, L1710–1720 | `bernstein_orliczPsi1_sum_ge_le`, `bernstein_orliczPsi1_sum_le_neg_le`, `bernstein_orliczPsi1_abs_sum_ge_le` |
| Lemma S.7 / A.7 (Hanson–Wright inequality) | `\label{lemma: Hanson-Wright inequality}`, L1722–1730 | `hansonWright_orliczPsi2`, `hansonWright_orliczPsi2_unitVar` |
| Lemma S.8 / A.8 (Matrix singular values) | `\label{lemma: concentration of matrix singular values}`, L1732–1739 | `singularValues_concentration_of_indepRows`, `singularValues_concentration_of_indepEntries`, `counterexample_unrestricted_vector_psi2` |
| Lemma S.9 / A.9 ($(Z^\top Z)^{-1}$ eigenvalues) | `\label{lemma: concentration of eigenvalues of ZtZ inverse}`, L1743–1759 | `prob_maxEigenvalue_inv_gramMatrix_gt`, `prob_minEigenvalue_inv_gramMatrix_lt` |
| Lemma S.10 / A.10 ($\widetilde{v}^\top Z Z^\top \widetilde{v}$) | `\label{lemma: concentration of vtZZtv}`, L1794–1807 | `prob_quadForm_Z_mul_transpose_gt`, `prob_quadForm_Z_mul_transpose_lt` |
| Lemma S.11 / A.11 (Gaussian Mills ratio) | `\label{lemma: gaussian tail}`, L1833–1846 | `gaussian_mills_bounds` |
| Lemmas S.12–S.14 / A.12–A.14 ($w$ good events) | `\label{lemma: E_1 of w}`, L1854–1896 | `prob_dotProduct_w_le_half_card`, `prob_dotProduct_V_sub_card_ge`, `prob_exists_abs_selfNormErrorVec_gt` |
| Lemmas S.15–S.17 / A.15–A.17 (Block-diagonal bounds) | L1917–2101 | `prob_blockDiagResidual_abs_sub_gt_le`, `expectation_blockExchangeable_approx_terms`, `prob_sum_weighted_sq_sub_gt_le`, `prob_blockWeight_chiSq_sub_gt_le` |
| Equations `(S.22)`–`(S.23)` (OLS decompositions) | L2178, L2530 | `olsTStat_eq_decomp`, `beta_div_olsStdErr_eq_decomp`, `olsTrueTStat_eq_decomp` |
| Lemma S.18 / B.1 (Berry–Esseen decomposition) | `\label{eqn: berry esseen bd use E delta Delta Phi AC together}`, L2198–2215 | `berryEsseenDecomp` |
| Lemma S.19 / C.1 (Power framework bound) | `\label{lemma: framework of pf of power}`, L2581–2605 | `power_framework_bound` |
| Lemmas S.20–S.22 / C.2–C.4 (Conditional power bounds) | L2744–2896 | `prob_power_approx_events_le`, `cond_berryEsseen_of_selfNormBound`, `gamma_bound_of_mem_E1_E2` |
| Corollary S.1 / C.1 (Block-diagonal power) | `\label{eqn: power difference Gaussian and Diagonal V}`, L3026–3044 | `blockDiag_exchangeable_power_approx`, `nonvacuity_blockDiag_exchangeable_power` |
| Lemma S.23 / C.5 (Properties of $\Delta \pi$) | `\label{lemma: properties of D pi}`, L3195–3205 | `exchangeablePowerDiff_pos_of_small_signal`, `exchangeablePowerDiff_neg_of_large_signal`, `tendsto_exchangeablePowerDiff_atTop`, `counterexample_lemmaS23_part1` |

## Formalization Notes

All citations refer to the compiled source `ArxivVersionFinal.tex` (strictly prior to `\end{document}` at line 3270) of Zifeng Zhang, Peng Ding, Wen Zhou, and Haonan Wang, *With random regressors, least squares inference is robust to correlated errors with unknown correlation structure*, `arXiv:2410.05567v1` (2024-10-07).

*Note on compiled supplementary numbering*: In `ArxivVersionFinal.tex`, `\renewcommand{\thelemma}{S.\@arabic\c@lemma}` at line 1327 is overridden by `\renewcommand{\thelemma}{A.\@arabic\c@lemma}` at line 1378, and line 1678 executes `\setcounter{lemma}{2}` without resetting `\thelemma`. Consequently, Supplementary Lemmas S.3, S.8, and S.23 (in Section C, where line 2507 sets `\thelemma` to `C.`) render in the compiled document as Lemmas A.3, A.8, and C.5, respectively. Note also that `exists_fixedRegressorCounterexample_witness` in [`FixedRegressorCounterexample.lean`](Papers/arxiv_2410_05567/FixedRegressorCounterexample.lean) formalizes the paper's own fixed-regressor failure benchmark (`ArxivVersionFinal.tex:L516-533` and `\label{discussion}`, line 1076) rather than refuting a paper claim, whereas the three items below document literal notation/boundary slips paired with shared-carrier Lean counterexamples and sharp repaired theorems.

### 1. Lyapunov Triangular CLT Hypothesis (Supplementary Lemma S.3 / Compiled Lemma A.3)

- **Compiled source location**: `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`), lines 1680–1688, `\label{lemma: Lyapounov triangle CLT}` (rendered as Lemma A.3 in Section A.2.1; referred to as Lemma S.3).
- **Statement discrepancy**: The stated Lyapunov condition requires only finiteness of the limit,
  $$\lim_{n \to \infty} \sum_{i=1}^{r_n} \frac{1}{s_n^{2+\eta}} \mathbb{E}(|\xi_{n,i}|^{2+\eta}) < \infty,$$
  rather than convergence to $0$ (as required by Lehmann and Romano, 2005, Corollary 11.2.1). In addition, the conclusion writes $X_{n,i}$ in place of $\xi_{n,i}$. Under the weaker condition $< \infty$, the normalized row sums need not converge in distribution to $\mathcal{N}(0, 1)$.
- **Lean counterexample**: [`counterexample_lyapunov_lim_lt_top`](Papers/arxiv_2410_05567/QuadraticAsymptotics.lean#L129) ([`exists_rademacher_lyapunov_lim_lt_top_not_gaussian`](Papers/arxiv_2410_05567/QuadraticAsymptotics.lean#L85)) constructs `r n = 1`, `ξ n _ x = x`, `s n = 1`, and `η = 1` on `TauCeti.Probability.rademacherMeasure`. Every stated condition holds—independence, zero mean, finite variance sum $s_n^2 = 1 > 0$, finite $(2+\eta)$-th moments, and Lyapunov ratio identically equal to $1$ (so the limit $L = 1 < \infty$)—yet the normalized sum is Rademacher with characteristic function $\cos(\pi) = -1 \ne e^{-\pi^2/2}$ at $\pi$, so it does not converge in distribution to $\mathcal{N}(0, 1)$.
- **Repaired theorem**: [`lyapunov_triangular_clt`](Papers/arxiv_2410_05567/QuadraticAsymptotics.lean#L50) replaces `< \infty` with `Tendsto ... atTop (𝓝 0)` and is proved under standard Lean axioms.

### 2. Vector Sub-Gaussian Norm Quantifier Domain (Supplementary Lemma S.8 / Compiled Lemma A.8)

- **Compiled source location**: `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`), lines 1732–1739, `\label{lemma: concentration of matrix singular values}` (rendered as Lemma A.8 in Section A.2.2; referred to as Lemma S.8).
- **Statement discrepancy**: Following the statement of Vershynin (2010, Theorem 5.39), line 1737 writes the vector sub-Gaussian norm as
  $$\|\mathbf{z}_i\|_{\psi_2} = \sup_{\mathbf{t} \in \mathbb{R}^d} \|\mathbf{t}^\top \mathbf{z}_i\|_{\psi_2}$$
  with $\mathbf{t}$ ranging over all of $\mathbb{R}^d$ rather than the Euclidean unit sphere $\|\mathbf{t}\|_2 = 1$ (or unit ball $\|\mathbf{t}\|_2 \le 1$, as in Vershynin, 2010, Definition 5.22). For any isotropic random vector $\mathbf{z}_i$ ($\mathbb{E}[\mathbf{z}_i \mathbf{z}_i^\top] = I_d$) in dimension $d \ge 1$, homogeneity $\|c \mathbf{t}^\top \mathbf{z}_i\|_{\psi_2} = |c|\,\|\mathbf{t}^\top \mathbf{z}_i\|_{\psi_2}$ makes the unrestricted set $\{\|\mathbf{t}^\top \mathbf{z}_i\|_{\psi_2} : \mathbf{t} \in \mathbb{R}^d\}$ unbounded above.
- **Lean counterexample**: [`counterexample_unrestricted_vector_psi2`](Papers/arxiv_2410_05567/SubgaussianMatrix.lean#L314) ([`not_bddAbove_orliczPsi2_inner_univ`](Papers/arxiv_2410_05567/SubgaussianMatrix.lean#L229), [`exists_isotropic_not_bddAbove_psi2_inner`](Papers/arxiv_2410_05567/SubgaussianMatrix.lean#L295)) shows for every $d \ge 1$ on the $d$-fold product of `TauCeti.Probability.rademacherMeasure` that $\mathbf{z}$ is centered and isotropic with uniformly bounded unit-sphere Orlicz norms $\sup_{\|\mathbf{t}\|_2 = 1} \|\mathbf{t}^\top \mathbf{z}\|_{\psi_2} < \infty$, whereas `Set.range (fun t : Fin d → ℝ ↦ orliczPsiNorm 2 (fun ω ↦ t ⬝ᵥ z ω) P)` is not bounded above (`¬ BddAbove ...`).
- **Repaired theorem**: [`singularValues_concentration_of_indepRows`](Papers/arxiv_2410_05567/SubgaussianMatrix.lean#L382) restricts the uniform $\psi_2$-Orlicz bound hypothesis to unit-sphere vectors `‖WithLp.toLp 2 t‖ = 1` (and [`singularValues_concentration_of_indepEntries`](Papers/arxiv_2410_05567/SubgaussianMatrix.lean#L502) derives the entrywise-independent matrix specialization used by Theorem 2.1 and Theorem 3.1).

### 3. Zero-Signal Boundary in Small-Signal Power Gain (Supplementary Lemma S.23, Part (1) / Compiled Lemma C.5)

- **Compiled source location**: `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`), lines 3188 and 3195–3200, `\label{lemma: properties of D pi}` (rendered as Lemma C.5 in Section C.2; referred to as Lemma S.23).
- **Statement discrepancy**: Line 3188 states $h \in [0, \infty)$ and Part (1) at line 3200 states that for $\rho \in (0, 1 - c_{\min}]$, if
  $$h \le \frac{1}{2}\sqrt{1 - \rho}\left(z_\alpha + \sqrt{z_\alpha^2 + 12}\right),$$
  then $\Delta \pi(h, \rho) > 0$. At $h = 0$, the upper bound holds (since the right-hand side is strictly positive for every $z_\alpha \in \mathbb{R}$), yet $\pi(0, \rho) = \mathbb{E}[\Phi(-z_\alpha)] = \Phi(-z_\alpha) = \pi(0, 0)$, so $\Delta \pi(0, \rho) = 0 \not> 0$. In the proof (line 3222), the second derivative with respect to $T$ contains an overall factor of $h$, which vanishes identically when $h = 0$, so strict convexity fails at $h = 0$.
- **Lean counterexample**: [`exchangeablePowerDiff_zero_signal`](Papers/arxiv_2410_05567/PowerComparison.lean#L100) proves $\Delta \pi(0, \rho) = 0$ identically, and [`counterexample_lemmaS23_part1`](Papers/arxiv_2410_05567/PowerComparison.lean#L122) ([`exists_lemmaS23_part1_counterexample`](Papers/arxiv_2410_05567/PowerComparison.lean#L109)) constructs an explicit witness ($c_{\min} = 1/4$, $\rho = 1/2 \in (0, 1 - c_{\min}]$, $z_\alpha = 1 > 0$, $h = 0$) satisfying all stated conditions while refuting $0 < \Delta \pi(h, \rho)$.
- **Repaired theorem**: [`exchangeablePowerDiff_pos_of_small_signal`](Papers/arxiv_2410_05567/PowerComparison.lean#L196) adds the hypothesis `0 < h`, aligning with the strict alternative regime $h > 0$ in `(1)` (`\label{eq::alternative}`, line 781), and completes the proof of strict power gain via strict convexity on $[0, \infty)$ and Jensen's inequality.
