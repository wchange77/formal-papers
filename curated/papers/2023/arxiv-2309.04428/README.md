# Soft Quantization using Entropic Regularization (`arXiv:2309.04428v1`)

## Formalization Notes

The following four mathematical discrepancies appear in the source preprint (`arXiv:2309.04428v1`). Each is accompanied in `namespace Papers.arxiv_2309_04428` by a formally verified counterexample under all standing hypotheses and an amended theorem.

### 1. Dropped-Marginal Discrete Entropy Objective (Section 3.3, Eq. (3.16))

- **Source statement**: In Section 3.3 (Eq. (3.16)), the discrete soft quantization problem (Section 3.1, Eq. (3.5)) is rewritten as
  $$\min_{\pi : \pi_2 \in P} \iint_{\mathcal{X} \times \mathcal{X}} d^r \, \mathrm{d}\pi - \lambda H(\pi),$$
  dropping the second-marginal cross-entropy contribution $-\lambda H(\pi_2)$ while allowing the second marginal $\pi_2$ to vary.
- **Note**: The cross-entropy identity $H(\pi, P \times Q) = H(P) + H(Q)$ (Section 3.3, Eq. (3.15)) eliminates $H(\pi, P \times Q)$ up to an additive constant only when *both* marginals $P$ and $Q$ are fixed. When $\pi_2$ is free to vary, minimizing $\mathbb{E}_\pi[d^r] - \lambda H(\pi)$ favors spreading $\pi_2$ to increase $H(\pi)$.
- **Counterexample and formalization**: `eq_Wasserstein_2_counterexample` (`DiracCounterexamples.lean`) constructs $X = \{0, 1\}$, $P = \delta_0$, $m = 2$, $\lambda = 10$, $r = 2$, where $\delta_0$ is the unique soft-quantization minimizer with cost $0$, yet the product plan $\delta_0 \times (\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1)$ achieves $\mathbb{E}_\pi[d^2] - 10 H(\pi) = \frac{1}{2} - 10 \log 2 < 0$. Exact discrete entropy equivalence for fixed marginals is proved in `discrete_entropic_eq_sub_shannonEntropy` and `discrete_softQuant_eq_entropy_min` (`Quantization.lean`).

### 2. Zero-Regularization ($\lambda \to 0^+$) Tessellation Limit at Ties (Section 4.1)

- **Source statement**: In Section 4.1 (*Soft tessellation*), the $\lambda = 0$ limit of $p_j \sigma_\lambda(d(\xi, y_1)^r, \dots, d(\xi, y_m)^r)_j$ is stated as $1$ whenever $d(\xi, y_j)^r = \min_k d(\xi, y_k)^r$ and $0$ otherwise.
- **Note**: Whenever two or more support points $y_j$ with $p_j > 0$ achieve the minimum distance simultaneously, assigning $1$ to each minimizer violates $\sum_{j=1}^m p_j \sigma_{\lambda=0, j} = 1$.
- **Counterexample and formalization**: `soft_to_voronoi_tie_counterexample` (`SoftTessellation.lean`) exhibits $m = 2$, $p = (\frac{1}{2}, \frac{1}{2})$, $x = (0, 0)$, where $p_j \sigma_\lambda(x)_j = \frac{1}{2} \neq 1$ for all $\lambda > 0$. `tendsto_mul_weightedSoftmin_nhdsGT_zero_tie` (`SoftTessellation.lean`) proves that on the minimizer set $S_{\min}$ with positive total weight, the exact $\lambda \to 0^+$ limit is $p_j / \sum_{k \in S_{\min}} p_k$, reducing to $1$ when the minimizer is unique (`tendsto_mul_weightedSoftmin_nhdsGT_zero_of_unique_min`).

### 3. Norm Exponent in Weighted $\ell^p$ Power Derivative (Example 4.1, Section 4.2)

- **Source statement**: In Example 4.1 (Section 4.2), the partial derivative of $\|y - \xi\|_p^r = \left(\sum_{\ell=1}^d w_\ell |y_\ell - \xi_\ell|^p\right)^{r/p}$ is written as
  $$\frac{\partial}{\partial y_j} \|y - \xi\|_p^r = r w_j \|\xi - y\|_p^{\frac{r - p}{p}} |y_j - \xi_j|^{p - 1} \operatorname{sign}(y_j - \xi_j).$$
- **Note**: Because $\|y - \xi\|_p$ already includes the $1/p$ outer exponent, $\frac{\mathrm{d}}{\mathrm{d}u}(u^{r/p}) = \frac{r}{p} u^{(r - p)/p}$ equals $\frac{r}{p} \|y - \xi\|_p^{r - p}$, so the exponent on $\|\xi - y\|_p$ is $r - p$, not $(r - p)/p$.
- **Counterexample and formalization**: `example41_exponent_counterexample` (`SoftTessellation.lean`) evaluates $d = 1$, $w = 1$, $p = 2$, $r = 4$, $y - \xi = 2$, where the true derivative is $32$ while the $(r - p)/p$ formula yields $16 \neq 32$. `hasDerivAt_weightedLpNorm_rpow_update` and `hasDerivAt_weightedLpNorm_sub_rpow_update` (`SoftTessellation.lean`) prove the exact derivative with exponent $r - p$.

### 4. Unconditional Large-$\lambda$ Dirac Optimality and Hessian Scaling (Theorem 1.1, Section 4.3 Eq. (4.5), Appendix A)

- **Source statement**: Theorem 1.1 (Section 1 and proof in Section 4.3) states without tail or order hypotheses that there exists $\lambda_0 > 0$ such that the best approximation in the entropy-regularized quantization problem is the Dirac measure $\delta_a$ (written $P = \delta_a$ in Theorem 1.1) for every $\lambda > \lambda_0$, where $a$ is the center of $P$. Its proof (Section 4.3, Eq. (4.5)) writes $\nabla^2 \min_\lambda = -\lambda^{-1} \Sigma$, states that the first term in Eq. (4.5) is $O(1)$ and the second is $O(\lambda^{-1})$ so Eq. (4.5) is positive definite for $\lambda$ sufficiently small and hence $y_i = a$ is a minimum for all $\lambda$, while Appendix A writes $\exp(-\lambda x_i)$ and scales the softmin Hessian $\sigma\sigma^\top - \operatorname{diag}(\sigma)$ by $\lambda$ instead of $\lambda^{-1}$.
- **Discrepancies**:
  1. Unconditional existence of $\lambda_0 > 0$ for global Dirac optimality fails both for $r = 1$ on compactly supported measures and for $r = 2$ on heavy-tailed distributions such as $\mathrm{Exp}(1)$ (also studied in Section 5).
  2. In Section 4.3, Eq. (4.5), the $O(\lambda^{-1})$ covariance term enters with a *minus* sign ($2 \|v_j - \bar{v}\|^2 - (4/\lambda)\operatorname{Cov}_P(v_j - \bar{v}, v_j - \bar{v})$), so positive definiteness at $(a, \dots, a)$ holds for *large* $\lambda$ ($\lambda > 2 \max_{\|u\|=1} \operatorname{Cov}_P(u, u)$), and fails for small $\lambda$.
  3. In Appendix A, the softmin Hessian is $\lambda^{-1}(\sigma\sigma^\top - \operatorname{diag}(\sigma))$ (with weights $\exp(-x_i/\lambda)$), not $\lambda(\sigma\sigma^\top - \operatorname{diag}(\sigma))$.
- **Counterexample and formalization**:
  - `thm_198_r1_discrete_counterexample` (`DiracCounterexamples.lean`): for $r = 1$ and $P = \frac{1}{2}(\delta_{-1} + \delta_1)$ on $\mathbb{R}$, $0$ is a $1$-center with Dirac cost $1$, whereas $Q = P$ has strictly lower fixed- and free-marginal cost $-\lambda \log((1 + e^{-2/\lambda})/2) < 1$ for every $\lambda > 0$.
  - `thm_198_r2_expMeasure_counterexample` (`DiracCounterexamples.lean`): for $r = 2$ and $P = \mathrm{Exp}(1)$ on $\mathbb{R}$, $1$ is the quadratic center with Dirac cost $1$, whereas for every $\lambda > 0$ the two-point mixture $(1 - e^{-2R})\delta_1 + e^{-2R}\delta_R$ with $R = 2\lambda + 5$ (and its Gibbs update) has strictly smaller quantization cost than $\delta_1$.
  - `subgaussian_dirac_global_min`, `subgaussian_softQuantValue_eq_dirac`, and `bounded_dirac_global_min` (`LargeLambda.lean`): repaired global Dirac optimality for $r = 2$ when $P$ is directionally $v$-sub-Gaussian around $a$ and $\lambda > 2v$ (in particular, when $\|\xi - a\| \le R$ $P$-a.e. and $\lambda > 2R^2$).
  - `hessian_pos_of_large_lambda` and `hessian_pos_of_two_mul_variance_lt` (`LargeLambda.lean`): repaired positive definiteness of the second directional derivative at $(a, \dots, a)$ for $\lambda > 2 \max_{\|u\|=1}\operatorname{Cov}_P(u, u)$, paired with the small-$\lambda$ counterexamples `not_isLocalMin_center_of_small_lambda` and `center_not_localMin_small_lambda_counterexample` (`LargeLambda.lean`).
  - `hasDerivAt_unweightedSigma_update` and `appendix_softmin_hessian_counterexample` (`SoftTessellation.lean`): exact $\lambda^{-1}$-scaled softmin Hessian and disproof of the $\lambda$-scaled formula.

## Source & Attribution

- **Title**: *Soft Quantization using Entropic Regularization*
- **Author(s)**: Rajmadan Lakshmanan, Alois Pichler
- **Copyright**: Copyright © 2023 Rajmadan Lakshmanan, Alois Pichler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.04428 (`arXiv:2309.04428v1`, submitted 2023-09-08); arXiv `math.PR`, `cs.LG`, `math.OC` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, algorithms, and amended theorems in *Soft Quantization using Entropic Regularization* (`arXiv:2309.04428v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where statements in `arXiv:2309.04428v1` require refinement or additional hypotheses as stated, both explicit counterexamples on genuine carriers and amended theorems are formalized (see `## Formalization Notes`):

1. **Dropped-marginal discrete entropy objective (Section 3.3, Eq. (3.16))**: exact Shannon-entropy equivalence is proved for fixed marginals (`discrete_entropic_eq_sub_shannonEntropy`, `discrete_softQuant_eq_entropy_min`), while `eq_Wasserstein_2_counterexample` shows that dropping the second-marginal entropy when the second marginal varies yields an inequivalent problem.
2. **Zero-regularization ($\lambda \to 0^+$) Voronoi limit at distance ties (Section 4.1)**: `soft_to_voronoi_tie_counterexample` refutes assigning limit weight $1$ to all tied minimizers, and `tendsto_mul_weightedSoftmin_nhdsGT_zero_tie` establishes the exact normalized limit $p_j / \sum_{k \in S_{\min}} p_k$.
3. **Weighted $\ell^p$ norm exponent (Example 4.1, Section 4.2)**: `example41_exponent_counterexample` refutes the $(r - p) / p$ exponent in $\frac{\partial}{\partial y_j} \|y - \xi\|_p^r$, and `hasDerivAt_weightedLpNorm_rpow_update` proves the exact derivative with exponent $r - p$.
4. **Large-regularization Dirac optimality and Hessian scaling (Theorem 1.1, Section 4.3 Eq. (4.5), Appendix A)**: `thm_198_r1_discrete_counterexample` ($r = 1$) and `thm_198_r2_expMeasure_counterexample` ($r = 2$, $\mathrm{Exp}(1)$) show that unconditional large-$\lambda$ Dirac optimality fails as stated, while `subgaussian_dirac_global_min`, `subgaussian_softQuantValue_eq_dirac`, and `bounded_dirac_global_min` prove global Dirac optimality for $r = 2$ under directional sub-Gaussianity ($\lambda > 2v$) and bounded support ($\lambda > 2R^2$). Likewise, `hessian_pos_of_large_lambda` and `hessian_pos_of_two_mul_variance_lt` establish positive definiteness of the Hessian at the center configuration for large $\lambda$ (with small-$\lambda$ refutation `not_isLocalMin_center_of_small_lambda`), and `hasDerivAt_unweightedSigma_update` / `appendix_softmin_hessian_counterexample` establish the $\lambda^{-1}$ scaling of the softmin Hessian.

Section 5 of the paper presents empirical simulation plots ($\mathcal{N}(0,1)$, $\mathrm{Exp}(1)$, $\Gamma(2,2)$, $U((0,1)^2)$, $\mathcal{N}(0,\Sigma)$) rather than theorem statements; the theoretical behavior of $\mathrm{Exp}(1)$ in Section 5 is addressed analytically in `thm_198_r2_expMeasure_counterexample`.

## Module Map

- `Papers/arxiv_2309_04428.lean`: top-level umbrella importing all modules below.
- [`Papers/arxiv_2309_04428/Preliminaries.lean`](Papers/arxiv_2309_04428/Preliminaries.lean): Wasserstein distance, KL divergence support inclusion, smooth minimum and conditional smooth minimum ($\lambda = 0$ and $\lambda > 0$), Jensen/Chernoff bounds, $\lambda \to 0^+$ convergence, equivariance/nesting properties, and softmin directional derivatives (Section 2).
- [`Papers/arxiv_2309_04428/SoftTessellation.lean`](Papers/arxiv_2309_04428/SoftTessellation.lean): discrete weighted smooth minimum and softmin weights, zero-regularization Voronoi limits, location objective and Fréchet gradients, stochastic gradient weight-simplex invariance and Robbins–Monro step sizes, weighted $\ell^p$ derivative, empirical cumulant expansion, and softmin Hessian (Sections 4.1–4.2 and Appendix A).
- [`Papers/arxiv_2309_04428/Quantization.lean`](Papers/arxiv_2309_04428/Quantization.lean): finitely supported probability measures, classical and entropic quantization objectives, explicit Gibbs transport plans (Proposition 3.1, Lemma 3.5), marginal-improvement inequality (Proposition 3.6), discrete Shannon-entropy formulation, optimal support weights, and unregularized support-minimum representation (Sections 3 and 4.1).
- [`Papers/arxiv_2309_04428/MeasureCenter.lean`](Papers/arxiv_2309_04428/MeasureCenter.lean): $r$-centers of probability measures via Fréchet barycenters, quadratic mean characterization, and exact quantization cost of Dirac targets (Section 4.3).
- [`Papers/arxiv_2309_04428/DiracCounterexamples.lean`](Papers/arxiv_2309_04428/DiracCounterexamples.lean): counterexamples to the dropped-marginal discrete entropy objective (Section 3.3, Eq. (3.16)) and unconditional large-$\lambda$ Dirac optimality (Theorem 1.1) for $r = 1$ and $r = 2$ (Sections 1, 3.3, 4.3, and 5).
- [`Papers/arxiv_2309_04428/LargeLambda.lean`](Papers/arxiv_2309_04428/LargeLambda.lean): repaired global Dirac optimality for $r = 2$ under directional sub-Gaussianity and bounded support, and second-order stationarity and Hessian threshold at the center configuration (Sections 1 and 4.3).
