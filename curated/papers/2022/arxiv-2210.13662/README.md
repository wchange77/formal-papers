# Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A Lesson From Fano

Lean 4 formalization of the mathematical definitions, theorems, algorithms, and mechanism bounds
from:

- **Authors**: Chuan Guo, Alexandre Sablayrolles, Maziar Sanjabi
- **Title**: *Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A Lesson From Fano*
- **Source**: `arXiv:2210.13662v2` (https://arxiv.org/abs/2210.13662)

## Source & Attribution

- **Title**: *Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A Lesson From Fano*
- **Author(s)**: Chuan Guo, Alexandre Sablayrolles, Maziar Sanjabi
- **Copyright**: Copyright © 2022 Chuan Guo, Alexandre Sablayrolles, Maziar Sanjabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13662 (`arXiv:2210.13662v2`); arXiv cs.LG (2022, revised 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical definitions, theorems, propositions, algorithms, and analytic mechanism
bounds from `arXiv:2210.13662v2` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Sections 2, 3, 4 & Appendix A.1 (`Papers.arxiv_2210_13662.DataReconstruction`)**:
  - Dataset-adjoining private learning mechanisms $\mathcal{M}(\mathcal{D} \cup \{\mathbf{z}_k\})$
    (`datasetKernel`) with partial-knowledge records $\mathbf{z}_k = (\mathbf{x}, \mathbf{u}_k)$
    (`attrRecord`), pure $\epsilon$-DP via max-divergence (`IsPureDPKernel`),
    $(\alpha, \epsilon)$-Rényi DP via order-$\alpha$ Rényi divergence (`IsRenyiDPKernel`),
    and $\epsilon$-mutual information DP (`IsMutualInfoDP`, `sections/fano.tex:45-56`) with
    post-processing invariance (`IsMutualInfoDP.postProcess`).
  - Discrete data reconstruction game (Section 3 and Figure 1): prior baseline success rate
    $p^* = \max_m \mathbf{p}_m$ (`baselineSuccessProb`) and its Bayes optimality among
    observation-independent guessing strategies (`priorGuessSuccess_le_baselineSuccessProb`),
    deterministic and randomized adversary success, error, and normalized reconstruction advantage
    $\mathrm{Adv} = (\mathbb{P}(\hat{k} = k) - p^*) / (1 - p^*)$ (`attackSuccessProb`,
    `attackErrorProb`, `attackAdvantage`, `randAttackSuccessProb`, `randAttackErrorProb`,
    `randAttackAdvantage`, Eq. 1), suboptimal fixed-guess bounds (`attackAdvantage_const_le_zero`,
    `attackAdvantage_const_neg_of_lt_baseline`), delta-prior behavior (`baselineSuccessProb_pure`,
    `attackSuccessProb_pure_le`), and $(\eta, \gamma)$-Reconstruction Robustness (`IsReRo`, Eq. 2)
    with its repaired equivalence to $0$-$1$ error reconstruction advantage bounds
    (`isReRo_zeroOneLoss_iff_attackSuccessProb_le`, `attackAdvantage_le_of_isReRo`,
    `randAttackAdvantage_le_of_isReRo`, `isReRo_zeroOneLoss_witness`).
  - Mixture KL and double-sum representations of mutual information (`mutualInfoReal_eq_sum_klDiv`,
    `mutualInfoReal_eq_double_sum`, Eq. 18 & Eq. 9), Rényi entropy $H_\alpha(X)$
    (`renyiEntropyReal`, Eq. 14), the $\alpha$-scaled escort distribution $X_\alpha$ (`escortPMF`),
    Arimoto–Rényi conditional entropy $H_\alpha(X \mid Y)$ (`arimotoCondEntropy`, Eq. 15), and
    Arimoto mutual information $I_\alpha(X; Y)$ (`arimotoMutualInfo`, Eq. 16) with its closed-form
    escort representation (`arimotoMutualInfo_eq_escort`) and bridge to Sibson mutual information
    (`arimotoMutualInfo_eq_toReal_sibsonMutualInfo`).

- **Appendix A.1 Posterior Form & $\alpha \to 1$ Limits (`Papers.arxiv_2210_13662.ArimotoLimits`)**:
  - Equivalence of `arimotoCondEntropy` with the posterior exponential representation
    (`arimotoCondEntropy_eq_marginal_posterior`, `arimotoCondEntropy_eq_paper_eq18`, Eq. 15 with
    the outer sum over $y$ restored).
  - Convergence and right-continuity as $\alpha \to 1$ ($\alpha \to 1^+$) of Rényi entropy
    (`tendsto_renyiEntropyReal_nhdsWithin_one`, `continuousWithinAt_renyiEntropyReal_Ici_one`),
    Arimoto–Rényi conditional entropy (`tendsto_arimotoCondEntropy_nhdsWithin_one`,
    `continuousWithinAt_arimotoCondEntropy_Ici_one`), and Arimoto mutual information
    (`tendsto_arimotoMutualInfo_nhdsWithin_one`, `continuousWithinAt_arimotoMutualInfo_Ici_one`).

- **Sections 4, 5.1 & 6.1 (`Papers.arxiv_2210_13662.Fano`)**:
  - Finite-output MAP estimator optimality (`mapEstimator`, `attackSuccessProb_le_mapEstimator`,
    `attackAdvantage_mapEstimator_nonneg`).
  - Fano's inequality in the data reconstruction game for finite and general measurable output
    spaces (`condEntropy_le_binEntropy_add_error_mul_log`,
    `shannonEntropy_sub_mutualInfoReal_le_fano`, `shannonEntropy_sub_mutualInfoReal_le_fano_rand`,
    Eq. 3), the Fano functions $f(t)$ (`fanoFunc`, Eq. 4) and $f_\mu(t)$ (`fanoEpsFunc`, Eq. 6,
    formalized with parameter `ε`), derivative and monotonicity on $[0, 1 - 1/M]$ and
    $[1 - 1/M, 1]$ (`hasDerivAt_fanoEpsFunc`, `strictAntiOn_fanoEpsFunc`,
    `strictMonoOn_fanoEpsFunc`, Eq. 7), minimum feasible errors (`condFanoMinError`, Eq. 5;
    `fanoMinError`, with repaired comparison `fanoMinError_le_condFanoMinError`), Algorithm 1
    binary search convergence (`fanoBisect`, `fanoBisect_invariant`,
    `abs_fanoBisect_mid_sub_fanoMinError_le`), and the Algorithm 1 advantage bound
    (`fanoAdvantageBound`, `attackAdvantage_le_fanoAdvantageBound`,
    `randAttackAdvantage_le_fanoAdvantageBound`, `fanoAdvantageBound_nontrivial_witness`).
  - Comparison with the Salamatian et al. (2020) closed-form bound
    (`fanoAdvantageBound_uniform_le_closedForm`, `fanoAdvantageBound_uniform_lt_closedForm`),
    monotonicity in $\mu$ (`fanoAdvantageBound_mono_eps`), anti-monotonicity in $M$
    (`fanoAdvantageBound_uniform_anti_card`), and uniform-prior $O(\log M)$ scaling with exact
    asymptotic limit $\lim_{M \to \infty} \mathrm{fanoAdvantageBound}(\mathrm{Unif}(M), c \log M) = c$
    and finite-$M$ separation at $c = 1/2$ (`uniform_log_scaling_attackErrorProb_ge`,
    `uniform_log_scaling_attackAdvantage_le`, `randAttackAdvantage_uniform_log_scaling_le`,
    `tendsto_fanoAdvantageBound_uniform_mul_log`, `fanoAdvantageBound_uniform_fin4_lt_fin2_at_half_log`,
    `fanoAdvantageBound_uniform_fin2_ne_fin4_at_half_log`, Section 5.1).

- **Appendix A.1 Generalized Fano & Algorithm 2 (`Papers.arxiv_2210_13662.GeneralizedFano`)**:
  - Binary Rényi divergence for all $\alpha \ge 1$ (`binaryRenyiDiv`) coupled to canonical
    `InformationTheory.renyiDiv` on `ProbabilityTheory.bernoulliMeasure`
    (`binaryRenyiDiv_eq_toReal_renyiDiv_bernoulli`).
  - Sason–Verdú generalized Fano inequality (`arimotoCondEntropy_le_log_card_sub_binaryRenyiDiv`,
    `arimotoCondEntropy_le_log_card_sub_renyiDiv_bernoulli`, Eq. 17) for all $\alpha \ge 1$, data
    processing inequality for Sibson and Arimoto mutual information
    (`sibsonMutualInfo_escort_comp_le`, `arimotoMutualInfo_comp_le`, via
    `InformationTheory.sibsonMutualInfo_comp_right_le`), Algorithm 2 binary search convergence
    (`genFanoBisect`, `genFanoBisect_invariant`, `abs_genFanoBisect_mid_sub_genFanoMinError_le`),
    and the Algorithm 2 generalized Fano advantage bound on both finite and arbitrary measurable
    output spaces (`genFanoAdvantageBound`, `genFanoAdvantageBound_one_eq_fanoAdvantageBound`,
    `attackAdvantage_le_genFanoAdvantageBound`, `randAttackAdvantage_le_genFanoAdvantageBound`,
    `attackAdvantage_le_genFanoAdvantageBound_of_sibson`,
    `randAttackAdvantage_le_genFanoAdvantageBound_of_sibson`).

- **Section 5.2 & Appendix A.2 (`Papers.arxiv_2210_13662.RandomizedResponse`)**:
  - Generalized randomized response (`randomizedResponseKernel`, Eq. 8), its auxiliary pure
    $\epsilon$-DP guarantee (`isPureDPKernel_randomizedResponseKernel`), exact Bayes posterior
    (`posterior_randomizedResponse_uniform`), exact mutual information under a uniform prior
    (`mutualInfoReal_randomizedResponse_uniform`, Eq. 9), and exact attainment of equality in
    Fano's inequality by the MAP estimator (`condEntropy_randomizedResponse_uniform_eq_fano`,
    `fanoAdvantageBound_randomizedResponse_uniform`, `randomizedResponse_nontrivial_witness`,
    Appendix A.2).

- **Sections 2, 4, 5.1, 6.1 & Appendix B (`Papers.arxiv_2210_13662.Bounds`)**:
  - Parallel and adaptive sequential composition of MI-DP (`IsMutualInfoDP.prodMk`,
    `IsMutualInfoDP.pi`, `IsMutualInfoDP.adaptiveCompose`, `adaptiveCompose_nontrivial_witness`),
    canonical bridges from `PaperLib` DP and RDP carriers (`vecDatasetKernel`,
    `isRenyiDPKernel_vecDatasetKernel_of_isMechanismRenyiDP`,
    `isRenyiDPKernel_iff_isMechanismRenyiDP`,
    `isPureDPKernel_vecDatasetKernel_of_isDifferentiallyPrivate`,
    `isPureDPKernel_iff_isRelationDP`), and the $\alpha \to \infty$ coincidence of
    $(\alpha, \epsilon)$-RDP with pure $\epsilon$-DP
    (`isPureDPKernel_of_eventually_isRenyiDPKernel`, `isPureDPKernel_of_forall_isRenyiDPKernel`,
    `isPureDPKernel_iff_forall_isRenyiDPKernel`).
  - Theorem 1 establishing $I_\alpha(X_\alpha, \kappa) \le \epsilon$ on
    arbitrary measurable output spaces, $I_\alpha(X; Y) \le \epsilon$, and $I(X; Y) \le \epsilon$
    for $(\alpha, \epsilon)$-RDP mechanisms across all $\alpha \ge 1$
    (`IsRenyiDPKernel.isMutualInfoDP`, `IsRenyiDPKernel.mutualInfoReal_le`,
    `IsRenyiDPKernel.sibsonMutualInfo_escort_le`, `IsRenyiDPKernel.sibsonMutualInfo_escort_toReal_le`,
    `IsRenyiDPKernel.arimotoMutualInfo_le`).
  - Balle et al. (2022) $(\alpha, \epsilon)$-RDP reconstruction success and advantage baseline
    bounds and their $\inf_{\alpha > 1}$ envelope (`attackSuccessProb_le_rdp_baseline`,
    `randAttackSuccessProb_le_rdp_baseline`, `attackAdvantage_le_rdp_baseline`,
    `randAttackAdvantage_le_rdp_baseline`, `attackAdvantage_le_iInf_rdp_baseline`,
    `randAttackAdvantage_le_iInf_rdp_baseline`, Section 6.1).

- **Sections 5.2, 6.2, 6.3 & Appendices A.3, B (`Papers.arxiv_2210_13662.GaussianMechanism`)**:
  - Multivariate Gaussian mechanism $(Y \mid X = m) = \mathbf{e}_m + \mathcal{N}(0, \sigma^2
    \mathbf{I}_d)$ (`gaussianMechanismKernel`, Eq. 10) on `EuclideanSpace ℝ (Fin d)` with
    $L_2$-sensitivity $\Delta = \max_{m, l} \|\mathbf{e}_m - \mathbf{e}_l\|_2$ (`l2Sensitivity`),
    its $(\alpha, \alpha \Delta^2 / (2\sigma^2))$-RDP guarantee
    (`isRenyiDPKernel_gaussianMechanismKernel`), Theorem 2 specialized Gaussian mutual information
    bound (`mutualInfoReal_gaussianMechanismKernel_le`, `isMutualInfoDP_gaussianMechanismKernel`,
    , Eq. 19), and its dominance and strict improvement over
    $\Delta^2 / (2\sigma^2)$ (`gaussianMIBound_le_rdpBound`, `gaussianMIBound_lt_rdpBound`).
  - Asymptotic vanishing as $\sigma \to \infty$ (`tendsto_gaussianMIBound_atTop`,
    `attackAdvantage_gaussianMechanismKernel_le_div`,
    `tendsto_gaussianMechanism_advantage_bound_atTop`), Bayesian white-box Gaussian MAP
    log-posterior score bridged to the coordinate Gaussian log-density (`gaussianMAPScore`,
    `log_prior_mul_prod_gaussianPDFReal_eq_gaussianMAPScore`, Appendix A.3), the 3-genotype
    VKORC1 pharmacogenetics non-vacuity and suboptimal/uniform negative-advantage witnesses
    (`iwpc_pharmacogenetics_gaussian_witness`, `iwpc_uniform_guess_neg_advantage`, Section 6.2),
    and $T$-step product and adaptive Gaussian DP-SGD RDP composition (`gaussianMechanismPiKernel`,
    `isRenyiDPKernel_dpsgd_gaussian_pi`, `attackAdvantage_dpsgd_gaussian_pi_le_fanoAdvantageBound`,
    `adaptiveGaussianDPSGDKernel`, `isRenyiDPKernel_adaptiveGaussianDPSGDKernel`,
    `attackAdvantage_adaptiveGaussianDPSGDKernel_le_fanoAdvantageBound`,
    `dpsgd_gaussian_pi_witness`, Section 6.3).

- **End-to-End Combined Bounds (`Papers.arxiv_2210_13662`)**:
  - End-to-end Algorithm 1 and Algorithm 2 advantage bounds for arbitrary $(\alpha, \epsilon)$-RDP
    mechanisms ($\alpha \ge 1$) on arbitrary measurable output spaces
    (`attackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel`,
    `randAttackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel`,
    `attackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel`,
    `randAttackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel`), specialized generalized
    Fano bounds for the Gaussian mechanism and $T$-step DP-SGD, and an $\alpha = 2$
    continuous-output non-degenerate witness (`genFanoAdvantageBound_gaussian_alpha_two_witness`).

Empirical Monte-Carlo simulations, linear-regression training runs on the IWPC clinical dataset, and
GPT-2 language-model fine-tuning runs in Section 6 are experimental evaluations rather than
mathematical theorems; their theoretical bounds, composition laws, asymptotics, and estimator
formulas are formalized in `Fano.lean`, `Bounds.lean`, `GaussianMechanism.lean`, and
`Papers/arxiv_2210_13662.lean`.

## Formalization Notes

Three minor repairable statements in `arXiv:2210.13662v2` required sharpened hypotheses,
corrected directions, or weakened implication signs (plus one display summation restoration); for
each repaired statement, a zero-`sorry` standard-Lean-axioms counterexample to the literal
printed formulation is formalized in `Papers/arxiv_2210_13662/Errata.lean` alongside the sharp
repair:

1. **Reconstruction Robustness (ReRo) equivalence and $\eta \ge 0$ (`sections/data_reconstruction.tex:35-37`, `arXiv:2210.13662v2`)**:
   - The printed text sets $\ell(\mathbf{z}_k, \hat{\mathbf{z}}) = \mathds{1}(\hat{\mathbf{z}} = \mathbf{z}_k)$ with $\eta = 0$ and writes "if $\mathcal{M}$ is $(\eta,\gamma)$-ReRo with $\eta < 1$ then $\mathrm{Adv} \le (\gamma - p^*)/(1 - p^*)$".
   - Under the equality indicator $\mathds{1}(\hat{\mathbf{z}} = \mathbf{z}_k)$, the event $\{\ell \le 0\}$ is $\{\hat{\mathbf{z}} \ne \mathbf{z}_k\}$ (error probability rather than success probability); on the uniform binary identity game (`Bool`), `Papers.arxiv_2210_13662.isReRo_eqIndicatorLoss_zero_not_implies_attackSuccessProb_le` proves that $(0, 0)$-ReRo holds while $\mathbb{P}(\hat{k} = k) = 1 > 0$.
   - Even with the repaired $0$-$1$ error loss $\ell(\mathbf{z}_k, \hat{\mathbf{z}}) = \mathds{1}(\hat{\mathbf{z}} \ne \mathbf{z}_k)$ (`zeroOneLoss`), allowing $\eta < 0$ makes $\{\ell \le \eta\} = \emptyset$ vacuously; `Papers.arxiv_2210_13662.isReRo_zeroOneLoss_neg_eta_not_implies_advantage_le` refutes the bound at $\eta = -1, \gamma = 0$.
   - **Sharp repair**: using `zeroOneLoss` and $0 \le \eta < 1$, both the equivalence and advantage bound hold (`Papers.arxiv_2210_13662.isReRo_zeroOneLoss_iff_attackSuccessProb_le`, `Papers.arxiv_2210_13662.attackAdvantage_le_of_isReRo`, `Papers.arxiv_2210_13662.randAttackAdvantage_le_of_isReRo`).

2. **Direction of the Fano error minimization inequality (`sections/fano.tex:56`, `arXiv:2210.13662v2`)**:
   - After showing $f_\mu(t^*) \le f(t^*) \le 0$, the printed text writes $t^* \le \min \{t \in [0, 1] : f_\mu(t) \le 0\}$. Because minimizing over the larger feasible set $\{f_\mu \le 0\} \supseteq \{f \le 0\}$ decreases the minimum, the valid inequality is $\min \{t \in [0, 1] : f_\mu(t) \le 0\} \le t^*$.
   - `Papers.arxiv_2210_13662.fanoMinError_lt_condFanoMinError_counterexample` exhibits strict `<` on the uniform binary constant channel with $\mu = \frac{1}{2}\log 2$.
   - **Sharp repair**: `Papers.arxiv_2210_13662.fanoMinError_le_condFanoMinError` proves the valid lower bound on $t^*$ (and hence upper bound on advantage in Algorithm 1).

3. **Uniform-prior $O(\log M)$ scaling equivalence symbol (`sections/bounds.tex:29-30`, `arXiv:2210.13662v2`)**:
   - In `sections/bounds.tex:29-30`, the algebraic display writes $\Leftrightarrow$ between Fano's inequality $H(X) - I(X; Y) \le H(E) + \mathbb{P}(E=1)\log(M - 1)$ and its weakened consequence $I(X; Y) \ge (1 - \mathbb{P}(E=1))\log M - \log 2$. Only the forward implication $\Rightarrow$ holds in general; `Papers.arxiv_2210_13662.fano_log_scaling_rev_implication_witness` and `Papers.arxiv_2210_13662.fano_log_scaling_rev_implication_false` refute the reverse implication $\Leftarrow$ at $M = 2$, $t = 0$, $I = \frac{1}{2}\log 2$.
   - For the approximate scaling statement at $\epsilon \approx c \log M$ (`sections/bounds.tex:32`), `Papers.arxiv_2210_13662.tendsto_fanoAdvantageBound_uniform_mul_log` captures the asymptotic convergence $\lim_{M \to \infty} \mathrm{fanoAdvantageBound}(\mathrm{Unif}(M), c \log M) = c$, while `Papers.arxiv_2210_13662.fanoAdvantageBound_uniform_fin4_lt_fin2_at_half_log` and `Papers.arxiv_2210_13662.fanoAdvantageBound_uniform_fin2_ne_fin4_at_half_log` in `Fano.lean` record the finite-$M$ separation between $M = 2$ and $M = 4$ at $c = 1/2$.

4. **Arimoto–Rényi conditional entropy summation index (`sections/appendix.tex:35`, `arXiv:2210.13662v2`)**:
   - Equation 15 (`sections/appendix.tex:35`) omits the outer summation sign $\sum_y$ inside the logarithm of $H_\alpha(X \mid Y)$; `Papers.arxiv_2210_13662.arimotoCondEntropy_eq_paper_eq18` formalizes the exact identity with $\sum_y$ restored.

## Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2, Section 3, Figure 1, Section 4 & Appendix A.1 (DP, RDP, MI-DP, Arimoto info, Advantage, ReRo) | `Papers/arxiv_2210_13662/DataReconstruction.lean` | `datasetKernel`, `IsPureDPKernel`, `IsRenyiDPKernel`, `IsMutualInfoDP`, `renyiEntropyReal`, `escortPMF`, `arimotoCondEntropy`, `arimotoMutualInfo`, `baselineSuccessProb`, `attackAdvantage`, `randAttackAdvantage`, `IsReRo`, `attackAdvantage_le_of_isReRo` |
| Appendix A.1 (Posterior Eq. 15 form & $\alpha \to 1$ limits) | `Papers/arxiv_2210_13662/ArimotoLimits.lean` | `arimotoCondEntropy_eq_paper_eq18`, `tendsto_renyiEntropyReal_nhdsWithin_one`, `tendsto_arimotoCondEntropy_nhdsWithin_one`, `tendsto_arimotoMutualInfo_nhdsWithin_one` |
| Section 4, Section 5.1 & Section 6.1 (MAP, Fano bound, Algorithm 1, Salamatian comparison, $O(\log M)$ scaling) | `Papers/arxiv_2210_13662/Fano.lean` | `mapEstimator`, `condEntropy_le_binEntropy_add_error_mul_log`, `shannonEntropy_sub_mutualInfoReal_le_fano`, `fanoEpsFunc`, `fanoMinError`, `fanoBisect_invariant`, `fanoMinError_le_condFanoMinError`, `fanoAdvantageBound`, `attackAdvantage_le_fanoAdvantageBound`, `randAttackAdvantage_le_fanoAdvantageBound`, `fanoAdvantageBound_uniform_lt_closedForm`, `tendsto_fanoAdvantageBound_uniform_mul_log`, `fanoAdvantageBound_uniform_fin4_lt_fin2_at_half_log` |
| Appendix A.1 (Generalized Fano Eq. 17, Arimoto/Sibson DPI & Algorithm 2 for $\alpha \ge 1$) | `Papers/arxiv_2210_13662/GeneralizedFano.lean` | `binaryRenyiDiv`, `binaryRenyiDiv_eq_toReal_renyiDiv_bernoulli`, `arimotoCondEntropy_le_log_card_sub_binaryRenyiDiv`, `sibsonMutualInfo_escort_comp_le`, `arimotoMutualInfo_comp_le`, `genFanoAdvantageBound`, `genFanoBisect_invariant`, `genFanoAdvantageBound_one_eq_fanoAdvantageBound`, `attackAdvantage_le_genFanoAdvantageBound_of_sibson`, `randAttackAdvantage_le_genFanoAdvantageBound_of_sibson` |
| Section 5.2 & Appendix A.2 (Randomized response & Fano tightness) | `Papers/arxiv_2210_13662/RandomizedResponse.lean` | `randomizedResponseKernel`, `isPureDPKernel_randomizedResponseKernel`, `posterior_randomizedResponse_uniform`, `condEntropy_randomizedResponse_uniform_eq_fano`, `mutualInfoReal_randomizedResponse_uniform`, `fanoAdvantageBound_randomizedResponse_uniform`, `randomizedResponse_nontrivial_witness` |
| Sections 2, 4, 5.1, 6.1 & Appendix B (MI-DP composition, $\alpha \to \infty$ limit, Theorem 1, RDP baseline) | `Papers/arxiv_2210_13662/Bounds.lean` | `IsMutualInfoDP.prodMk`, `IsMutualInfoDP.pi`, `IsMutualInfoDP.adaptiveCompose`, `vecDatasetKernel`, `isPureDPKernel_iff_forall_isRenyiDPKernel`, `IsRenyiDPKernel.isMutualInfoDP`, `IsRenyiDPKernel.sibsonMutualInfo_escort_le`, `IsRenyiDPKernel.arimotoMutualInfo_le`, `attackSuccessProb_le_rdp_baseline`, `attackAdvantage_le_iInf_rdp_baseline` |
| Sections 5.2, 6.2, 6.3, Appendix A.3 & B (Theorem 2, $\sigma \to \infty$, Gaussian MAP, DP-SGD) | `Papers/arxiv_2210_13662/GaussianMechanism.lean` | `gaussianMechanismKernel`, `l2Sensitivity`, `isRenyiDPKernel_gaussianMechanismKernel`, `gaussianMIBound`, `mutualInfoReal_gaussianMechanismKernel_le`, `gaussianMIBound_lt_rdpBound`, `tendsto_gaussianMechanism_advantage_bound_atTop`, `gaussianMAPScore`, `log_prior_mul_prod_gaussianPDFReal_eq_gaussianMAPScore`, `iwpc_pharmacogenetics_gaussian_witness`, `iwpc_uniform_guess_neg_advantage`, `gaussianMechanismPiKernel`, `adaptiveGaussianDPSGDKernel`, `isRenyiDPKernel_adaptiveGaussianDPSGDKernel`, `dpsgd_gaussian_pi_witness` |
| Source formalization notes & counterexamples | `Papers/arxiv_2210_13662/Errata.lean` | `isReRo_eqIndicatorLoss_zero_not_implies_attackSuccessProb_le`, `isReRo_zeroOneLoss_neg_eta_not_implies_advantage_le`, `fanoMinError_lt_condFanoMinError_counterexample`, `fano_log_scaling_rev_implication_false` |
| End-to-end combined RDP, Gaussian & DP-SGD advantage bounds | `Papers/arxiv_2210_13662.lean` | `attackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel`, `randAttackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel`, `attackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel`, `randAttackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel`, `attackAdvantage_gaussianMechanismKernel_le_fanoAdvantageBound`, `attackAdvantage_gaussianMechanismKernel_le_genFanoAdvantageBound`, `dpsgd_rdp_budget_fanoAdvantageBound`, `genFanoAdvantageBound_gaussian_alpha_two_witness` |
