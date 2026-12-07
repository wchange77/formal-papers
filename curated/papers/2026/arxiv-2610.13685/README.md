# On Privacy Mechanism Design Under a Bounded $\alpha$-Lift Leakage Constraint with $\chi^2$-Utility

Lean 4 formalization of `arXiv:2610.13685v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Privacy Mechanism Design Under a Bounded $\alpha$-Lift Leakage Constraint with $\chi^2$-Utility*
- **Author(s)**: Amirreza Zamani, Mohammad Amin Zarrabian, Parastoo Sadeghi, Mikael Skoglund
- **Copyright**: Copyright © 2026 Amirreza Zamani, Mohammad Amin Zarrabian, Parastoo Sadeghi, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13685 (`arXiv:2610.13685v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, remarks, lemmas, propositions, theorems,
corollaries, and concrete numerical examples of `arXiv:2610.13685v1` under standard Lean axioms,
with all declarations encapsulated in `namespace Papers.arxiv_2610_13685` and built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.colStochasticSet`,
`Matrix.colStochastic`, `ProbabilityTheory.IsProbDist`, `Optimization.SimplexMixture`,
`InformationTheory.discreteKLDiv`, `InformationTheory.klDiv`, `InformationTheory.chiSqDiv`,
`InformationTheory.mutualInfo`, `InformationTheory.renyiDiv`, `EuclideanSpace ℝ K`,
`Matrix.toEuclideanLin`, `Matrix.singularValue`, `Matrix.spectralNorm`, `Matrix.pinv`,
`convexHull`, and `Set.extremePoints`).

## Section-to-Module Mapping

| Paper Section | Content | Lean 4 Module |
|:--- |:--- |:--- |
| Section II (System Model & Divergences) | Diagonal whitening matrices, strictly positive priors, column-stochastic channels (`Matrix.colStochasticSet`), $\chi^2$-divergence, KL divergence (`InformationTheory.discreteKLDiv`), $\alpha$-lift, Rényi divergence (`InformationTheory.renyiDiv`), Pinsker's inequality, and Remark 1 | `Papers/arxiv_2610_13685/Defs.lean` |
| Section II (Mechanisms & Problem Formulation) | Remark 2, posterior mixtures and Bayes channels (Eqs. (4)–(5)), $\chi^2$-information utility, variance & Bayes MSE identities, mutual-information bridge (`InformationTheory.mutualInfo`) & bound (Eq. (1)), Problem (3) (constraint (2)) over general posterior laws, and Remark 3 | `Papers/arxiv_2610_13685/Mechanisms.lean` |
| Section II & Section III.D | Proposition 1 (compact-graph Carathéodory support reduction and maximum attainment), Theorem 2 (Eq. (45)), and Proposition 4 (Eqs. (46)–(47)) | `Papers/arxiv_2610_13685/GeneralLeakage.lean` |
| Section III (Invertible $P_{X\mid Y}$) | Perturbation coordinates (Eqs. (6)–(9), (11)), Lemma 1 (Eq. (10)), Lemma 2 (Eqs. (14)–(16)), and Proposition 2 (Eqs. (17)–(18)) | `Papers/arxiv_2610_13685/Coordinates.lean` |
| Section III (Exact Feasibility & Gap) | Budget thresholds (Eqs. (20)–(21)), equiprobable binary directional mechanism (Eqs. (22)–(23)), invertible-model MI $\delta = O(\sqrt{\epsilon})$ comparison, and Theorem 1 (Eqs. (24)–(25), (30)) | `Papers/arxiv_2610_13685/FeasibleMechanism.lean` |
| Section III.A | Proposition 3 (Eqs. (31)–(33) and data-dependent $O(\epsilon^{3/2})$/$O(\sqrt{\epsilon})$ orders), Corollary 1 (Eq. (35)), and Lemma 3 (Eq. (36)) | `Papers/arxiv_2610_13685/LineSearch.lean` |
| Section III.B & Section III.C | Point-wise Rényi-divergence privacy (Eqs. (37)–(40)), Corollary 2 (Eqs. (41)–(43)), Example 1 (medical disclosure), Example 2 (smart-meter disclosure), and rank-deficient leakage witnesses | `Papers/arxiv_2610_13685/RenyiPrivacy.lean` |

## Principal Declarations

| Paper Item | Lean Declaration(s) | Description |
|:--- |:--- |:--- |
| Section II Remark 1 | `alphaLift_le_maxLift`, `tendsto_alphaLift_atTop_maxLift` | Point-wise $\alpha$-lift is bounded above by the maximum lift $\max_x P(x)/P_X(x)$ and converges to it as $\alpha \to \infty$ |
| Section II Remark 2 | `ofReal_renyiDivVec_eq_renyiDiv`, `renyiDivVec_eq_mul_log_alphaLift`, `alphaLift_le_exp_iff_renyiDivVec_le`, `alphaLift_mono`, `renyiDivVec_mono`, `klDivVec_le_renyiDivVec`, `alphaLiftPow_two_eq_one_add_chiSqVec`, `renyiDivVec_two_eq_log_one_add_chiSqVec` | Finite-alphabet bridge to `InformationTheory.renyiDiv`, exact lift–Rényi conversion, monotonicity in order $\alpha$, and $\alpha = 2$ identity with $\chi^2$-divergence |
| Section II (Eqs. (4)–(5)) | `PosteriorMixture`, `bayesChannel`, `posteriorMixtureOfChannel`, `posteriorMixtureOfChannelRestricted`, `bayesChannel_posteriorMixtureOfChannel`, `bayesChannel_mul_prior_div_eq` | Equivalence between column-stochastic privacy channels $P_{U\mid Y}$ (restricted to positive-probability outputs) and posterior mixtures $(P_U, P_{Y\mid U})$ |
| Section II (Variance & MSE Identities) | `chiSqInfo_eq_sum_var_div`, `chiSqInfo_eq_sum_mse_reduction`, `chiSqInfo_nonneg`, `chiSqInfo_eq_zero_iff`, `ofReal_chiSqInfo_eq_chiSqDiv` | Normalized posterior variance and Bayes indicator MSE reduction identities for $\chi^2(Y; U)$ and bridge to `InformationTheory.chiSqDiv` |
| Eq. (1) | `ofReal_mutualInfoMix_eq_mutualInfo`, `abs_mutualInfoMix_sub_half_chiSqInfo_le`, `invertible_posteriorRatioSubOne_eq`, `thm_feasible_mi_comparison_asymptotic` | Bridge to `InformationTheory.mutualInfo`, local mutual-information bound $\lvert I(Y; U) - \frac{1}{2}\chi^2(Y; U)\rvert \le \frac{\delta}{6(1-\delta)^2}\chi^2(Y; U)$ for $\max_{u,y}\lvert q_u(y)/P_Y(y)-1\rvert \le \delta < 1$, and invertible-model $\delta = O(\sqrt{\epsilon})$ relation $g_u = D_Y^{-1} P_{X\mid Y}^{-1} D_X h_u$ |
| Proposition 1 | `exists_posteriorMixture_of_isAlphaLiftFeasibleLaw`, `prop_car1_cardinality_bound`, `prop_car1_law_cardinality_bound`, `prop_car1_channel_cardinality_bound`, `prop_car1_maximum_attained` | Support reduction $\lvert\mathcal{U}\rvert \le \lvert\mathcal{Y}\rvert$ (over arbitrary finite channels and general Borel posterior laws via compact-graph Carathéodory) and attainment of the maximum in Problem (3) |
| Section II Remark 3 | `optimalChiSqUtility_antitone_alpha` | Monotonicity $V_{\chi^2}(\epsilon, \beta) \le V_{\chi^2}(\epsilon, \alpha)$ for $1 < \alpha \le \beta$ |
| Lemma 1 (Eq. (10)) | `alphaLiftPow_eq_add_liftTaylorRemainder`, `abs_liftTaylorRemainder_le`, `lem_uniform_remainder`, `taylorCoeffK_two`, `taylorCoeffK_three` | Uniform quadratic Taylor expansion of $(\mathcal{L}^\alpha(X \to u))^\alpha$ with cubic remainder bound $K_{\alpha,\rho}\lVert h_u\rVert_\infty r_u^2$ |
| Lemma 2 (Eqs. (14)–(16)) | `lem_coordinates_posterior_inverse`, `lem_coordinates_utility`, `lem_coordinates_prior_singular_pair`, `lem_coordinates_orth_maps_orth`, `one_le_maxSingularValueW`, `lem_coordinates_exists_dominant_centered_singular_vector` | Whitened inverse operator $W = D_Y^{-1/2} P_{X\mid Y}^{-1} D_X^{1/2}$, exact quadratic utility $\sum_u P_U(u)\lVert W Z_u\rVert_2^2$, unit singular pair $(\sqrt{P_X}, \sqrt{P_Y})$, and dominant centered singular direction $v^\star \perp \sqrt{P_X}$ |
| Proposition 2 (Eqs. (17)–(18)) | `surrogateValue_eq`, `prop_surrogate_upper_bound`, `prop_surrogate_binary_attainment` | Optimal value $V_0(\epsilon, \alpha) = r_0^2(\epsilon)\sigma_{\max}^2(W)$ of the quadratic surrogate and binary equiprobable attainment at $Z_{u_{1,2}} = \pm r_0(\epsilon) v^\star$ |
| Theorem 1 (Eqs. (22)–(25), (30)) | `thm_feasible_channel_valid_and_private`, `thm_feasible_sandwich`, `thm_feasible_gap`, `thm_feasible_mechanism_suboptimality`, `thm_feasible_asymptotic_orders` | Exact feasibility of the scaled binary mechanism at radius $r_-(\epsilon;\rho)$, two-sided sandwich bounds on $V_{\chi^2}(\epsilon,\alpha)$, surrogate and mechanism gap bounds, and $O(\epsilon^{3/2})$ absolute / $O(\sqrt{\epsilon})$ relative orders |
| Proposition 3 (Eqs. (31)–(33)) | `mem_admissibleRadii_iff`, `prop_rho_choice_nonempty_iff`, `prop_rho_choice_mem_and_min`, `rhoEpsilon_asymptotic_and_admissible`, `prop_rho_choice_asymptotic_orders` | Characterization of admissible auxiliary radii $\mathcal{R}_\epsilon$, optimality of $\rho_\epsilon = \max\{\delta_0(\epsilon), \bar\delta_\epsilon\}$, and data-dependent $\rho_\epsilon = O(\sqrt{\epsilon})$ / $O(\epsilon^{3/2})$ gap orders |
| Corollary 1 (Eq. (35)) | `cor_alpha2_exact_lift`, `cor_alpha2_exact_optimum` | Exact quadratic lift relation for $\alpha = 2$ and exact closed-form optimum $V_{\chi^2}(\epsilon, 2) = (e^{2\epsilon}-1)\sigma_{\max}^2(W)$ |
| Lemma 3 (Eq. (36)) | `lem_line_search_continuous_nondecreasing`, `lem_line_search_sublevel_eq_Icc`, `lem_line_search_valid_and_utility`, `directionalLiftF_three` | Continuity and monotonicity of $F_s(r)$, closed-interval structure $[0, t_\epsilon]$ of exact line-search scales, exact utility $t_\epsilon^2\sigma_{\max}^2(W)$, and $\alpha = 3$ cubic formula |
| Section III.B (Eqs. (38)–(39)) & Corollary 2 (Eqs. (41)–(43)) | `exp_mul_renyiDivVec_eq_alphaLiftPow`, `renyi_lift_equivalence`, `cor_renyi_feasible_mechanism`, `cor_renyi_sandwich`, `cor_renyi_gap`, `cor_renyi_asymptotic_orders`, `cor_renyi_beta2_exact`, `prop_renyi_rho_choice_nonempty_iff`, `prop_renyi_rho_choice`, `thm_baghal5_renyi_equivalence` | Exact equivalence $V_{\mathrm{R}}(\eta,\beta) = V_{\chi^2}(\frac{\beta-1}{\beta}\eta, \beta)$ and Rényi-private mechanism design, sandwich bounds, gap bounds, $\beta = 2$ exactness, and Rényi radius choice |
| Section III.C (Examples 1–2) | `maxSingularValueW_sq_medical_le`, `example_medical_nonvacuity`, `example_medical_separation`, `lineSearchScale_antitone_alpha`, `lineSearchScale_two_eq`, `example_smartMeter_nonvacuity`, `example_smartMeter_lineSearch_antitone`, `example_rankDeficient_perfect_privacy` | Concrete $3 \times 3$ medical and smart-meter disclosure systems, $LDL^T$ certificate and explicit non-optimality of symmetric directional line search and $V_0$ upper bound violation at $\epsilon = 0.02, \alpha = 3$, fixed-direction antitonicity in $\alpha$ with $\alpha = 2$ coincidence, and rank-deficient perfect-privacy witness |
| Theorem 2 (Eq. (45)) | `thm_baghal5_general_problem_equivalence`, `thm_baghal5_exists_extreme_point_optimizer` | Exact equivalence of Problem (3) for arbitrary column-stochastic leakage $A$ and existence of an extreme-point optimizer on $\mathcal{Q}_\epsilon^{\mathrm{ex}}$ with $\lvert\mathcal{U}\rvert \le \lvert\mathcal{Y}\rvert$ |
| Proposition 4 (Eqs. (46)–(47)) | `prop_null_space_decomposition`, `prop_null_space_utility`, `prop_null_space_perfect_privacy_achievable`, `exists_positive_utility_perfect_privacy_iff_null_ne_zero` | Moore–Penrose null-space decomposition $q_u = P_Y + A^\dagger\Delta_u + z_u$, exact utility contribution, and characterization of positive utility at perfect privacy ($\epsilon = 0$) via $\operatorname{null}(A) \ne \{0\}$ |
