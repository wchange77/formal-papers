# Recovery Guarantees for Continual Learning of Dependent Tasks (`arXiv:2604.17578`)

Lean 4 formalization of *Recovery Guarantees for Continual Learning of Dependent Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights* (`arXiv:2604.17578v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` or custom axioms.

## Formalization Notes

### Source & Attribution

Adapted (AI-generated Lean 4 formalization notes) from Liangzu Peng, Uday Kiran Reddy Tadipatri, Ziqing Xu, Eric Eaton, and René Vidal, *Recovery Guarantees for Continual Learning of Dependent Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights*, `arXiv:2604.17578v1` (https://arxiv.org/abs/2604.17578). Original paper copyright © 2026 the author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5 of CC BY 4.0). No endorsement by or affiliation with the original authors is implied. See `Papers/arxiv_2604_17578/README.md` for full attribution details.

---

### Overview

All main recovery guarantees in `CL_AISTATS_2026.tex` (`arXiv:2604.17578v1`) — Theorem 1 (`theorem:general`, full version Theorem 4 / `theorem:general-appendix_n`), Corollaries 1–3, Theorem 2 (`theorem:regularization`, full version Theorem 5 / `theorem:regularization-full`), and Theorem 3 (`theorem:dependent-weights`) — hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) once six local statement discrepancies in auxiliary lemmas and intermediate algebra are adjusted. Below we document each discrepancy collegially alongside its public counterexample theorem in `Papers.arxiv_2604_17578.Counterexamples` and the corresponding amended statement.

---

### 1. Nonnegativity Condition `0 ≤ u` in Lemma 13 (`lemma:subG-basic`, `CL_AISTATS_2026.tex:2622–2628`)

- **Source statement**: For a sub-Gaussian random variable $\xi$ with proxy variance $\sigma^2$, $\mathbb{P}(\xi \ge u) \le \exp(-u^2 / (2\sigma^2))$ without restricting the sign of $u$.
- **Note**: Chernoff's bound optimizes $\exp(-\lambda u + \lambda^2 \sigma^2 / 2)$ over $\lambda \ge 0$; at $\lambda = u / \sigma^2$, nonnegativity requires $u \ge 0$. For $u < 0$, $\exp(-u^2 / (2\sigma^2)) < 1$ whereas $\mathbb{P}(\xi \ge u)$ can equal $1$ (for instance when $\xi = 0$ almost surely).
- **Counterexample**: `Papers.arxiv_2604_17578.counterexample_subG_basic_neg_u`.
- **Formalized statement**: `Papers.arxiv_2604_17578.subG_tail_bound` and `Papers.arxiv_2604_17578.subG_tail_bound_lt` include the standard hypothesis `0 ≤ u`, which holds at every call site in the paper.

### 2. Two-Sided Prefactor `2` in Lemma 15 (`lemma:Bernstein`, `CL_AISTATS_2026.tex:2636–2641`)

- **Source statement**: For independent zero-mean sub-exponential random variables $\xi_1, \dots, \xi_d$ with parameter $s$, $\mathbb{P}\!\left(\left|\sum_{i=1}^d \xi_i\right| \ge u\right) \le \exp\!\left(-\min\!\left(\frac{u^2}{2ds^2}, \frac{u}{2s}\right)\right)$ ($u > 0$).
- **Note**: Bounding the two-sided event $\{|\sum_i \xi_i| \ge u\} = \{\sum_i \xi_i \ge u\} \cup \{-\sum_i \xi_i \ge u\}$ by a union of two one-sided Chernoff bounds introduces a factor of $2$ in front of the exponential (for $d = 1$, $s = 1$, $u = 1$, and a Rademacher variable $\xi_1 \in \{\pm 1\}$, the left-hand side equals $1 > e^{-1/2}$). Only the one-sided upper tail $\mathbb{P}(\sum_i \xi_i \ge u)$ is invoked downstream in Lemma 16 (`lemma:norm-concentration`).
- **Counterexample**: `Papers.arxiv_2604_17578.counterexample_bernstein_two_sided_missing_two`.
- **Formalized statement**: `Papers.arxiv_2604_17578.measureReal_sum_ge_le_of_isSubExponentialPaper` proves the one-sided bound with prefactor $1$ (used in `prob_norm_sub_two_sigma_ge_le`), and `Papers.arxiv_2604_17578.measureReal_abs_sum_ge_le_of_isSubExponentialPaper` proves the two-sided bound with prefactor $2$.

### 3. Squared Factor `(C - 1)^2` in Lemma 10 (`lemma:single-trajectory`) and Lemma 2 (`lemma:er-point-wise-lhs`) (`CL_AISTATS_2026.tex:2498–2507`, `1690–1701`)

- **Source statement**: For $C > 1$ and nonnegative random variables $z_1, \dots, z_k$ with $\mathbb{E}[z_i] \ne 0$, Lemma 10 (`lemma:single-trajectory`, `CL_AISTATS_2026.tex:2505`) states
  $$\mathbb{P}\!\left(C \sum_{i=1}^k z_i \le \sum_{i=1}^k \mathbb{E}[z_i]\right) \le \exp\!\left(-\frac{C - 1}{2 C^2 \max_i (\mathbb{E}[z_i^2]/\mathbb{E}[z_i]^2)}\right),$$
  and Lemma 2 (`lemma:er-point-wise-lhs`, `L1690–1701`) propagates the same linear factor $(C - 1)$ into the numerator of the exponent.
- **Note**: Minimizing the Laplace-transform exponent $-(C - 1)\alpha \sum_i \mathbb{E}[z_i] + \frac{C^2 \alpha^2}{2}\left(\sum_i \mathbb{E}[z_i]\right)^2 \max_i (\mathbb{E}[z_i^2]/\mathbb{E}[z_i]^2)$ at $\alpha = \frac{C - 1}{C^2 \left(\sum_i \mathbb{E}[z_i]\right) \max_i (\mathbb{E}[z_i^2]/\mathbb{E}[z_i]^2)}$ (`L2525–2530`) yields $(C - 1)^2$ in the numerator, i.e., $-\frac{(C - 1)^2}{2 C^2 \max_i (\mathbb{E}[z_i^2]/\mathbb{E}[z_i]^2)}$. When $C \ge 2$ (including the specialization $C = 2$ used in Theorems 1–3), $(C - 1) \le (C - 1)^2$ makes the linear exponent valid, whereas for $1 < C < 2$ the inequality reverses.
- **Counterexample**: `Papers.arxiv_2604_17578.counterexample_single_trajectory_missing_sq` ($k = 1$, $C = 10/9 \in (1, 2)$, $z_1 \in \{9/10, 109/10\}$ with probabilities $99/100$ and $1/100$).
- **Formalized statement**: `Papers.arxiv_2604_17578.measureReal_sum_le_of_nonneg` and `Papers.arxiv_2604_17578.prob_empirical_le_population_le` prove the bound for all $C > 1$ with $(C - 1)^2$ in the exponent, while `measureReal_sum_le_of_nonneg_of_two_le` and `prob_empirical_le_population_le_of_two_le` recover the linear $(C - 1)$ form whenever $C \ge 2$.

### 4. Uniform vs. Pointwise Moment Bounds in Lemma 12 (`lemma:finite-kappa-M2`, `CL_AISTATS_2026.tex:2563–2568`)

- **Source statement**: Under Assumption 3 (`assumption:finite-moment`: pointwise $\mathbb{E}[\|G_{f,t}(x_1)\|_2^4] < \infty$ and $\mathbb{E}[\|G_{f,t}(x_1)\|_2^2] > 0$ for each $f \ne f^*$), both $\kappa < \infty$ and $M_2 < \infty$ hold.
- **Note**: Pointwise finiteness and positivity over an infinite parameter set $\Theta$ do not alone imply finiteness of the supremum $\kappa = \sup_{f \in \mathcal{F} \setminus \{f^*\}, w_t > 0} \mathbb{E}[\|G_{f,t}(x_1)\|_2^4]^{1/2} / \mathbb{E}[\|G_{f,t}(x_1)\|_2^2]$: functions supported on rare tail events of vanishing probability as $\theta \to \theta^*$ satisfy Assumptions 1–4 on a bounded ball $\Theta$ while their kurtosis ratios diverge as $\theta \to \theta^*$. By contrast, $M_2 < \infty$ does follow unconditionally from Assumptions 1, 2, and 4 (`bddAbove_secondMomentSet_of_assumptions`), and $\kappa < \infty$ holds whenever $\mathcal{F}$ is finite (`hasUniformMomentBounds_of_finite`) or scale-invariant such as linear predictors on Gaussian inputs (`example_kappa_sq_eq_three`).
- **Counterexample**: `Papers.arxiv_2604_17578.counterexample_finite_kappa_under_standing_assumptions`.
- **Formalized statement**: `Papers.arxiv_2604_17578.HasUniformMomentBounds` (and explicit `BddAbove (kurtosisRatioSet ...)` hypotheses in the uniform concentration and recovery theorems) records uniform boundedness of the kurtosis ratio set explicitly.

### 5. Trajectory Ball Inclusion and `4 C_{\max}` Constant in Lemma 1 (`lemma:assumption_example-full`, `CL_AISTATS_2026.tex:842–891`)

- **Source statement**: If each $g_i$ is $L_{g,i}$-Lipschitz and $\|f\|_{\mathcal{F}} := \sup_{z \in \mathbb{B}_{r'}(d_x)} \|f(z)\|_2$ with $r' := r \max_{t \in [T]} \prod_{i=1}^t L_{g,i}$, then Assumption 4 holds with $L_G = 2 L_{\mathcal{F}} \max_t \prod_{i=1}^t L_{g,i}$ and $K_G = \max(1, 2 r L_G + 2 C_{\max})$, where $C_{\max} = \max\{\sup_{\theta \in \Theta} \|f_\theta(g_{1:t}(0))\|_2, \|f^*(g_{1:t}(0))\|_2\}$.
- **Discrepancies**:
  1. Line 867 asserts $g_t \circ \cdots \circ g_1(z) \in \mathbb{B}_{r'}(d_x)$ for $z \in \mathbb{B}_r(d_x)$, which holds when $g_i(0) = 0$ for $i \ge 2$ (`g_{1:t}(0) = 0`) or when $r'$ is enlarged by $M_0 := \max_{t \in [T]} \|g_{1:t}(0)\|_2$.
  2. Line 880 bounds $\|G_{f,t}(0)\|_2 = \|f(g_{1:t}(0)) - f^*(g_{1:t}(0))\|_2$ by $C_{\max}$ instead of $2 C_{\max}$, so $\|G_{f,t}(z) + G_{f',t}(z)\|_2 \le 2 r L_G + 4 C_{\max}$.
- **Counterexamples**: `Papers.arxiv_2604_17578.counterexample_assumption_example_nonzero_at_zero` and `Papers.arxiv_2604_17578.counterexample_assumption_example_two_cmax`.
- **Amended statements**: `Papers.arxiv_2604_17578.assumption_example_full_general` (with $r' = r \max_t \prod_{i=1}^t L_{g,i} + M_0$ and $4 C_{\max}$) and `Papers.arxiv_2604_17578.assumption_example_full` (under $g_i(0) = 0$ with $r' = r \max_t \prod_{i=1}^t L_{g,i}$ and $4 C_{\max}$).

### 6. Intermediate Concentration and Radius-Optimization Algebra (`CL_AISTATS_2026.tex:947–1072`, `1152–1353`, `1609–1914`, `2003–2186`)

- **Source details**:
  1. In Proposition 1 (`prop:final_e_1_n`, `L1630`; proof `L1639–1641`, `L1669`, `L1671`, `L1673–1675`) and its Appendix B application (`L1164`, `L1181`, `L1203`, `L1212`, `L1214`, `L1222`, `L1225`, `L1317`, `L1325`), the discretization error is printed with $\varepsilon^2$ instead of linear $\varepsilon$, whereas Assumption 4 (`assumption:G-Lipschitz`, `L424`) bounds $\left|\|G_{f,t}(z)\|_2^2 - \|G_{f',t}(z)\|_2^2\right|$ linearly in $\|f - f'\|_{\mathcal{F}}$.
  2. In Proposition 2 (`prop:final_e_2_n`, `L1857`), the noise-norm union bound over $(t, i) \in \mathcal{M}$ has cardinality $|\mathcal{M}|$ (`M.card`, bounded by $Tm$) rather than $m$; similarly, in Proposition 3 (`prop:Mf_t`, `L2175–2185`), the event complement gives $1 - |\mathcal{F}(\varepsilon)|^T \exp(\cdots) - Tm \exp(\cdots)$ and converting $\frac{w_t}{n_t}$ to $\beta_t = \frac{m w_t}{n_t}$ scales the discretization bound accordingly, while in the knowledge distillation objective (`eq:obj-distill2`, `L2162–2163`) replacing negative empirical cross-terms $M_t(\hat{f}_t) < 0$ by $M_t(f^*) = 0$ preserves validity when upper-bounding $3^{T - 1 - t}$ by $4^{T - 1 - t}$.
  3. In Appendix B radius optimization (`L1165`, `L1349–1350`), bounding $\lambda(\Omega_T(f^*) - \Omega_T(\hat{f})) \le \lambda \Omega_T(f^*)$ uses nonnegativity of the regularizer (`0 ≤ reg θ`), polynomial growth $K_G(r) \le k_G r^\alpha$ (`L962`) is needed for $r \ge \bar{r}_x$, $(a + b)^\alpha \le 2^\alpha (a^\alpha + b^\alpha)$ replaces $\alpha(a^\alpha + b^\alpha)$ at `L1270–1271` (which fails for $0 < \alpha < 1$), and $(16\sigma/\sqrt{d_x})^\alpha = 16^\alpha \sigma^\alpha / d_x^{\alpha/2}$ replaces $(1/16)^\alpha \sigma^\alpha / d_x^{\alpha/2}$ (`L976`, `L996`, and `L1996`; cf. `L1343`). In Corollary 3 (`L1019–1027`; cf. `L1331`), setting $\varepsilon = (w_{\mathrm{avg}} T n'')^{-1}$ renders the bound invariant to positive rescaling of $w$, and in Corollary 2 (`L1002–1016`) retaining $K_G(0)$ in the $\varepsilon$-net choice allows $K_G(0) > 0$.
- **Counterexamples**: `Papers.arxiv_2604_17578.counterexample_prop_final_e1_eps_sq`, `Papers.arxiv_2604_17578.counterexample_rpow_add_alpha_factor`, and `Papers.arxiv_2604_17578.counterexample_rpow_sixteen_inv`.
- **Amended statements**: `prob_exists_QTerm_gt_le`, `prob_exists_MTerm_gt_le`, `prob_exists_tuple_sum_MtTerm_div_m_gt_le`, `distillTask_empirical_bound`, `rpow_add_le_two_rpow_mul_add`, `exists_radius_opt_bound`, `theorem_general_appendix`, `corollary_two_deterministic_input`, and `corollary_three_rate`.

## Source & Attribution

- **Title**: *Recovery Guarantees for Continual Learning of Dependent Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights*
- **Author(s)**: Liangzu Peng, Uday Kiran Reddy Tadipatri, Ziqing Xu, Eric Eaton, René Vidal
- **Copyright**: Copyright © 2026 Liangzu Peng, Uday Kiran Reddy Tadipatri, Ziqing Xu, Eric Eaton, René Vidal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17578 (`arXiv:2604.17578v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Covers Sections 1–3 and Appendices A–C and F of `CL_AISTATS_2026.tex` (`arXiv:2604.17578v1`), including the autoregressive continual regression setup, partial trajectory memory sets, Assumptions 1–4, all three main recovery guarantees (weighted experience replay with data-independent regularization, continual knowledge distillation under both `eq:obj-distill1` and `eq:obj-distill2`, and constrained data-dependent task weights), Corollaries 1–3, weight-schedule specializations, worked Gaussian/task-transition examples, discrepancy distance analysis, a joint non-vacuity witness on an infinite bounded parameter ball, and paired counterexamples for the local statement discrepancies documented in `## Formalization Notes`.
- **Out-of-scope prose**: Qualitative literature comparisons and informal future-work pointers (such as Remarks comparing prior bounds and Appendices D–E discussing noisy state transitions and misspecified regression) do not state standalone theorems and are summarized as context rather than theorem declarations.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2604_17578.lean` | Root umbrella re-exporting all modules in `namespace Papers.arxiv_2604_17578`. |
| `Papers/arxiv_2604_17578/Defs.lean` | Partial memory sets (`rowSet`, `colSet`, `taskSampleCount`, `nMin`, `wAvg`, `nEff`, `wRatioMax`), trajectories (`trajMap`, `markovHistory`), ball projection (`ballProj`), direct/truncated differences (`directDiff`, `truncDirectDiff`), standing assumptions (`IsDataModel`, `IsRealizableBoundedParam`, `HasFiniteDirectMoments`, `HasUniformMomentBounds`, `IsDirectDiffLipschitz`), moment suprema (`M2Val`, `kappaVal`), empirical functionals (`Bsq`, `QTerm`, `MTerm`, `MtTerm`, `weightedRecoveryError`), and continual learning objectives (`weightedReplayObj`, `distillPrevObj`, `distillTaskObj`, `IsGlobalMinimizer`). |
| `Papers/arxiv_2604_17578/BasicLemmas.lean` | Trajectory independence (`lemma:independent_trajectory`), improper exponential integral (`lemma:basic-integral`), second-moment inequality (`lemma:Ez2<Ez2`), single-trajectory lower tail (`lemma:single-trajectory`), quadratic memory-count bound (`lemma:quad<quad`), truncation-radius optimization (`lemma:opt_r`), and deterministic optimality decompositions for replay, distillation, and data-dependent weights. |
| `Papers/arxiv_2604_17578/HighDimStats.lean` | Coordinate/vector sub-Gaussian equivalence (`eq:def-subG-vec`), sub-Gaussian tail and second-moment bounds (`lemma:subG-basic`), centered-square sub-exponentiality (`lemma:subG->subE`), one-sided and two-sided Bernstein bounds (`lemma:Bernstein`), Euclidean norm concentration (`lemma:norm-concentration`), sample/noise radius union bounds (`lemma:delta_X-radius`), covering-net size bounds (`lemma:|F|<|Theta|`, `lemma:epsilon-net-size`), layer-cake identity (`lemma:E=P`), and `M_2` boundedness (`lemma:finite-kappa-M2`). |
| `Papers/arxiv_2604_17578/ConcentrationBounds.lean` | Ball projection mean-squared error (`lemma:proj_var_sg`), truncation bias bound (`lemma:b_sq_n`), pointwise empirical-to-population lower tail (`lemma:er-point-wise-lhs`), and uniform concentration of `QTerm` (`prop:final_e_1_n`). |
| `Papers/arxiv_2604_17578/NoiseConcentration.lean` | Conditional sub-Gaussian linear-quadratic MGF bounds and pointwise/uniform concentration for `MTerm` (`lemma:fixed_Mf`, `prop:final_e_2_n`) and `MtTerm` (`lemma:fixed_Mf_t`, `prop:Mf_t`). |
| `Papers/arxiv_2604_17578/TheoremGeneral.lean` | Full non-asymptotic weighted replay recovery theorem (`theorem_general_appendix`, `theorem:general-appendix_n`), noiseless specialization (`corollary_one_noiseless`), and deterministic-input specialization (`corollary_two_deterministic_input`). |
| `Papers/arxiv_2604_17578/TheoremGeneralRate.lean` | Scale-invariant finite-sample rate (`corollary_three_rate`), headline weighted replay guarantee (`theorem_general`, `theorem:general`), and Section 3.2 weight-choice lemmas (`singleTaskWeight`, `nEff_uniformWeight`, `samplePropWeight`). |
| `Papers/arxiv_2604_17578/TheoremRegularization.lean` | Continual knowledge distillation recovery bounds (`theorem_regularization_full_prev`, `theorem_regularization_full_task`, `theorem_regularization_prev`, `theorem_regularization_task`) for both `eq:obj-distill1` and `eq:obj-distill2` (`theorem:regularization-full`, `theorem:regularization`). |
| `Papers/arxiv_2604_17578/TheoremDependentWeights.lean` | Recovery bounds for constrained data-dependent weights (`theorem_dependent_weights_full`, `theorem_dependent_weights`, `theorem:dependent-weights`). |
| `Papers/arxiv_2604_17578/GaussianExamples.lean` | Task-specific predictor conjugation (`example_ft_equivalence`, `remark_linear_task_duality`), sufficient conditions for `assumption:G-Lipschitz` (`assumption_example_full_general`, `assumption_example_full`), Gaussian kurtosis invariance `κ^2 = 3` (`example_kappa_sq_eq_three`, `example_kappa_ten_pow_ten`), discrepancy distance formula `|s^2 - 1| * diam(Θ)^2` (`discrepancyDist_linear_gaussian_scaling`), and joint standing-assumption witness (`exists_joint_standing_assumptions_witness`). |
| `Papers/arxiv_2604_17578/Counterexamples.lean` | Public counterexample theorems paired with each formalization note in `## Formalization Notes`. |

## Source-to-Lean Cross-Reference (`CL_AISTATS_2026.tex`, `arXiv:2604.17578v1`)

| Source Label / Item | Location (`CL_AISTATS_2026.tex`) | Lean Declaration(s) (`Papers.arxiv_2604_17578`) |
|:--- |:--- |:--- |
| `remark:discrepancy-intro`, `remark:discrepancy` | L105–107, L492–495 | `discrepancyDist`, `discrepancyDist_linear_gaussian_scaling` |
| Problem setup (`eq:regress`–`eq:dependency-sample-level`, `fig:data-assumption-full`) | L234–265, L731–812 | `rowSet`, `colSet`, `taskSampleCount`, `nMin`, `wAvg`, `nEff`, `wRatioMax`, `trajMap`, `markovHistory` |
| Assumption 1 (`assumption:data`) | L390–393 | `IsSubGaussianCoordVec`, `inputSigmaAlg`, `trajPrefixSigmaAlg`, `trajPrefixSigmaAlg_eq_inputSigmaAlg`, `IsDataModel` |
| Assumption 2 (`assumption:Theta`) | L398–400 | `IsRealizableBoundedParam`, `functionClass` |
| Assumption 3 (`assumption:finite-moment`, `eq:def-G_ft`) | L401–410 | `directDiff`, `HasFiniteDirectMoments`, `HasUniformMomentBounds` |
| Assumption 4 (`assumption:G-Lipschitz`, `eq:f-Lipschiz`) | L411–426 | `lqTaskNorm`, `ballSupNorm`, `IsDirectDiffLipschitz` |
| Theorem 1 (`theorem:general`, `eq:def:kappa`, `eq:stat_recovery`) | L457–467 | `kappaVal`, `wRatioMax`, `theorem_general`, `singleTaskWeight`, `nEff_singleTaskWeight`, `wRatioMax_singleTaskWeight`, `weightedRecoveryError_singleTaskWeight`, `nEff_uniformWeight`, `wRatioMax_uniformWeight_one`, `samplePropWeight`, `wAvg_samplePropWeight`, `nEff_samplePropWeight`, `wRatioMax_samplePropWeight` |
| Example 1 (`example:kappa`) | L486–488 | `linearPredictor`, `example_kappa_sq_eq_three`, `example_kappa_ten_pow_ten` |
| Theorem 2 (`theorem:regularization`, `eq:obj-distill1`, `eq:obj-distill2`, `eq:distill1-bound2`) | L507–529 | `distillPrevObj`, `distillTaskObj`, `distillBeta`, `theorem_regularization_prev`, `theorem_regularization_task` |
| Theorem 3 (`theorem:dependent-weights`, `eq:general-cl-dependent-weight`, `eq:stat_recovery-dependent-weights`) | L550–573 | `depWeightsPolySigma`, `theorem_dependent_weights_full`, `theorem_dependent_weights` |
| Example A.1 & Remark A.1 (`example:ft`, `eq:tmp-dependency-fh`, `remark:linear-task`) | L817–832 | `cumulEquiv`, `taskPredictor`, `transformedTransition`, `taskPredictor_eq_comp_cumulEquiv`, `trajMap_transformedTransition`, `example_ft_equivalence`, `remark_linear_task_duality` |
| Lemma A.1 (`lemma:assumption_example-full`) | L842–852 | `lipProd`, `maxLipProd`, `trajMap_markovHistory_lipschitz`, `assumption_example_full_general`, `assumption_example_full` |
| Full Theorem 1 (`theorem:general-appendix_n`, `eq:def-M2`) | L947–981 | `M2Val`, `rBarX`, `rBarV`, `bsqCoeffVal`, `generalErrorBound`, `theorem_general_appendix` |
| Corollary 1 (`ν = 0`) | L983–1000 | `corollary_one_noiseless` |
| Corollary 2 (`σ = 0`) | L1002–1016 | `corollary_two_deterministic_input` |
| Corollary 3 (explicit finite-sample rate) | L1019–1027 | `bsqUnitCoeff`, `scaleInvPolySigma`, `corollary_three_rate` |
| Proposition B.1 (`prop:final_e_1_n`, `eq:def_Bsq`) | L1609–1633 | `Bsq`, `QTerm`, `prob_exists_QTerm_gt_le` |
| Lemma B.1 (`lemma:er-point-wise-lhs`) | L1690–1701 | `prob_empirical_le_population_le`, `prob_empirical_le_population_le_of_two_le`, `prob_QTerm_pos_le` |
| Lemma B.2 (`lemma:proj_var_sg`) | L1743–1765 | `ballProj`, `proj_var_sg_le`, `proj_var_sg_le_of_three_sigma_lt` |
| Lemma B.3 (`lemma:b_sq_n`, `eq:bound-Bsq1_n`) | L1811–1824 | `truncDirectDiff`, `bsq_le_of_three_sigma_lt` |
| Proposition B.2 (`prop:final_e_2_n`) | L1846–1860 | `MTerm`, `prob_exists_MTerm_gt_le` |
| Lemma B.4 (`lemma:fixed_Mf`) | L1918–1927 | `prob_MTerm_ge_le` |
| Full Theorem 2 (`theorem:regularization-full`) | L1975–2001 | `regularization_core_bound`, `theorem_regularization_full_prev`, `theorem_regularization_full_task` |
| Proposition C.1 (`prop:Mf_t`) | L2169–2181 | `MtTerm`, `prob_exists_tuple_sum_MtTerm_div_m_gt_le`, `prob_exists_tuple_sum_MtTerm_gt_le` |
| Lemma C.1 (`lemma:fixed_Mf_t`) | L2187–2196 | `prob_sum_MtTerm_ge_le`, `prob_sum_MtTerm_coeff_ge_le` |
| Lemma F.1 (`lemma:independent_trajectory`) | L2434–2446 | `iIndepFun_trajMap_of_indep`, `iIndepFun_trajMap` |
| Lemma F.2 (`lemma:basic-integral`) | L2467–2475 | `hasDerivAt_exp_mul_sub`, `integrableOn_mul_exp_Ioi`, `integral_mul_exp_Ioi` |
| Lemma F.3 (`lemma:Ez2<Ez2`) | L2480–2485 | `integral_sum_sq_le_of_nonneg` |
| Lemma F.4 (`lemma:single-trajectory`) | L2498–2507 | `measureReal_sum_le_of_nonneg`, `measureReal_sum_le_of_nonneg_of_two_le` |
| Lemma F.5 (`lemma:quad<quad`) | L2534–2543 | `sum_sq_div_card_le` |
| Lemma F.6 (`lemma:finite-kappa-M2`) | L2563–2565 | `bddAbove_secondMomentSet_of_assumptions`, `hasUniformMomentBounds_of_finite` |
| Proposition F.1 (`lemma:opt_r`) | L2570–2578 | `opt_r_bound` |
| Lemma F.7 (`lemma:subG-basic`) | L2622–2628 | `isSubGaussianCoordVec_iff_isSubgaussianVec`, `subG_tail_bound`, `subG_tail_bound_lt`, `subG_second_moment_le` |
| Lemma F.8 (`lemma:subG->subE`) | L2632–2634 | `IsSubExponentialPaper`, `isSubExponentialPaper_sq_sub_integral` |
| Lemma F.9 (`lemma:Bernstein`) | L2636–2641 | `measureReal_sum_ge_le_of_isSubExponentialPaper`, `measureReal_abs_sum_ge_le_of_isSubExponentialPaper` |
| Lemma F.10 (`lemma:norm-concentration`) | L2643–2648 | `prob_norm_sub_two_sigma_ge_le`, `prob_norm_gt_le_of_isSubGaussianCoordVec` |
| Lemma F.11 (`lemma:delta_X-radius`) | L2668–2673 | `prob_exists_norm_gt_le`, `prob_forall_norm_le_ge`, `prob_condNoise_norm_gt_le`, `prob_exists_mem_condNoise_norm_gt_le`, `prob_exists_all_condNoise_norm_gt_le` |
| Lemma F.12 (`lemma:|F|<|Theta|`) | L2688–2690 | `isCover_image_fParam` |
| Lemma F.13 (`lemma:epsilon-net-size`) | L2698–2704 | `exists_finset_eps_net_functionClass` |
| Lemma F.14 (`lemma:E=P`) | L2710–2715 | `integral_eq_integral_Ioi_measureReal_gt` |
| Joint standing-assumption witness | Sections 2–3 | `exists_joint_standing_assumptions_witness` |

See `## Formalization Notes` for formalization notes on local statement discrepancies and their paired counterexamples in `Papers.arxiv_2604_17578.Counterexamples`.
