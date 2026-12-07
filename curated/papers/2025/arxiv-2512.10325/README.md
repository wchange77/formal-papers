# Residual Subspace Evolution Strategies for Nonlinear Inverse Problems (`arXiv:2512.10325v1`)

Lean 4 formalization of the deterministic methodology, subspace descent theory, adaptive ridge parameter selection bounds, and analytical benchmark model properties from Francesco Alemanno, *Residual subspace evolution strategies for nonlinear inverse problems* (`arXiv:2512.10325v1`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered when formalizing Francesco Alemanno, *Residual subspace evolution strategies for nonlinear inverse problems* (`arXiv:2512.10325v1`).

### 1. Fixed-Matrix vs. Worst-Case Operator Norm in Appendix B, Eq. (42)

- **Source location**: `main.tex`, Appendix B, Eq. (42) (`eq:operator_norm`, line 519) in `arXiv:2512.10325v1`.
- **Source statement**: For a fixed matrix $\mathbf{B} \in \mathbb{R}^{m \times k}$ and $\lambda > 0$, Eq. (42) writes
  $$\|(\mathbf{B}^\top \mathbf{B} + \lambda I)^{-1} \mathbf{B}^\top\|_2 = \max_{\sigma \ge 0} \frac{\sigma}{\sigma^2 + \lambda}.$$
- **Discrepancy and counterexample**: For a fixed matrix $\mathbf{B}$, the Euclidean operator norm $\|(\mathbf{B}^\top \mathbf{B} + \lambda I)^{-1} \mathbf{B}^\top\|_2$ equals $\max_i \frac{\sigma_i(\mathbf{B})}{\sigma_i(\mathbf{B})^2 + \lambda}$ taken over the singular values $\sigma_i(\mathbf{B})$ of $\mathbf{B}$ rather than over all $\sigma \ge 0$; the right-hand side $\max_{\sigma \ge 0} \frac{\sigma}{\sigma^2 + \lambda} = \frac{1}{2\sqrt{\lambda}}$ is the worst-case supremum over all matrices $\mathbf{B}$ (when $m, k \ge 1$). For instance, taking $\mathbf{B} = 0 \in \mathbb{R}^{m \times k}$ gives
  $$\|(\mathbf{B}^\top \mathbf{B} + \lambda I)^{-1} \mathbf{B}^\top\|_2 = \|0\|_2 = 0 < \frac{1}{2\sqrt{\lambda}} = \max_{\sigma \ge 0} \frac{\sigma}{\sigma^2 + \lambda}$$
  for every $\lambda > 0$ (see `Papers.arxiv_2512_10325.ridgeOperator_zero_eq_zero` in `Papers/arxiv_2512_10325/RidgeBounds.lean`).
- **Formalization resolution**: In `Papers/arxiv_2512_10325/RidgeBounds.lean`, we formalize the universal upper bound
  $$\|(\mathbf{B}^\top \mathbf{B} + \lambda I_k)^{-1} \mathbf{B}^\top\|_{\mathrm{op}} \le \frac{1}{2\sqrt{\lambda}}$$
  for every $\mathbf{B} \in \mathbb{R}^{m \times k}$ and $\lambda > 0$ (`l2_opNorm_ridgeOperator_le`), and separately prove tightness across matrices $\mathbf{B}$ whenever $m, k \ge 1$ via the explicit rank-one matrix $\mathbf{B} = \sqrt{\lambda}\, e_0 e_0^\top$ (`exists_matrix_l2_opNorm_ridgeOperator_eq`). All downstream inequalities in Appendix B, including Eq. (43) (`norm_ridgeWeights_le`) and Eq. (46) (`norm_ridgeWeights_ridgeSchedule_le`), follow unchanged.

### 2. Formalization Notes

- **Rectangular singular-value shorthand in Appendix B (`main.tex:514`)**: For $\mathbf{B} \in \mathbb{R}^{m \times k}$ with singular value decomposition $\mathbf{B} = \mathbf{U}\boldsymbol{\Sigma}\mathbf{V}^\top$, the paper writes $(\boldsymbol{\Sigma}^2 + \lambda I)^{-1}\boldsymbol{\Sigma}$ in square-matrix shorthand for the $k \times m$ filtered singular-value matrix $(\boldsymbol{\Sigma}^\top \boldsymbol{\Sigma} + \lambda I_k)^{-1}\boldsymbol{\Sigma}^\top$.
- **Realized probe matrices (`main.tex:126, 175`)**: In Section 2 and Algorithm 1, probe directions are generated as $\mathbf{p}_i = \sigma \mathbf{g}_i$ from standard Gaussian draws $\mathbf{g}_i \sim \mathcal{N}(0, I_n)$. Because both Appendix A (Lemma 1) and Appendix B operate deterministically on the realized probe matrix $\mathbf{P} = [\mathbf{p}_1, \dots, \mathbf{p}_k] \in \mathbb{R}^{n \times k}$ and its residual-difference matrix $\mathbf{B} \in \mathbb{R}^{m \times k}$, the formalization parameterizes single steps by $\mathbf{P} : \mathrm{Matrix}\;(\mathrm{Fin}\;n)\;(\mathrm{Fin}\;k)\;\mathbb{R}$ and multi-step rollouts by sequences $\mathbf{P} : \mathbb{N} \to \mathrm{Matrix}\;(\mathrm{Fin}\;n)\;(\mathrm{Fin}\;k)\;\mathbb{R}$.

## Source & Attribution

- **Title**: *Residual subspace evolution strategies for nonlinear inverse problems*
- **Author(s)**: Francesco Alemanno
- **Copyright**: Copyright © 2025 Francesco Alemanno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10325 (`arXiv:2512.10325v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**:
  - **Core methodology & algorithm (`Papers/arxiv_2512_10325/Basic.lean`)**: Formalizes the quadratic residual energy $\phi(\mathbf{x}) = \frac{1}{2}\|F(\mathbf{x})\|_2^2$, the probe span $\operatorname{span}(\mathbf{P})$, the measured residual-difference matrix $\mathbf{B} = [F(\mathbf{x}_t + \mathbf{p}_1) - F(\mathbf{x}_t), \dots, F(\mathbf{x}_t + \mathbf{p}_k) - F(\mathbf{x}_t)]$, the affine probe surrogate $F(\mathbf{x}_t) + \mathbf{B}\mathbf{w}$, the Tikhonov-regularized subspace objective $\Psi(\mathbf{w}) = \frac{1}{2}\|\mathbf{r}_t + \mathbf{B}\mathbf{w}\|_2^2 + \frac{\lambda}{2}\|\mathbf{w}\|_2^2$, positive definiteness and invertibility of $\mathbf{B}^\top \mathbf{B} + \lambda I_k$ for $\lambda > 0$, the normal equations $(\mathbf{B}^\top \mathbf{B} + \lambda I_k)\mathbf{w}^* = -\mathbf{B}^\top \mathbf{r}_t$, unique global optimality of $\mathbf{w}^* = -(\mathbf{B}^\top \mathbf{B} + \lambda I_k)^{-1}\mathbf{B}^\top \mathbf{r}_t$, the residual-dependent ridge schedule $\lambda_t = \max(\beta \|\mathbf{r}_t\|_2^2, \epsilon)$, single-step RSES update $\mathbf{x}_{t+1} = \mathbf{x}_t + \mathbf{P}\mathbf{w}^*$, and deterministic multi-step rollout with tolerance stopping and best-iterate tracking (Algorithm 1).
  - **Subspace descent lemma (`Papers/arxiv_2512_10325/Descent.lean`)**: Formalizes Appendix A (Lemma 1), proving that when $F$ agrees with its first-order Taylor expansion $F(\mathbf{x}_t + z) = F(\mathbf{x}_t) + \mathbf{J}_t z$ for all $z \in \operatorname{span}(\mathbf{P})$ and $\lambda \ge 0$, any minimizer $\mathbf{w}_\star$ of $\Psi$ satisfies $\phi(\mathbf{x}_{t+1}) \le \phi(\mathbf{x}_t)$, with strict decrease $\phi(\mathbf{x}_{t+1}) < \phi(\mathbf{x}_t)$ whenever the projected gradient $G = \mathbf{P}^\top \mathbf{J}_t^\top F(\mathbf{x}_t)$ is nonzero, together with specialization to the closed-form RSES step and globally affine forward models.
  - **Adaptive ridge parameter bounds (`Papers/arxiv_2512_10325/RidgeBounds.lean`)**: Formalizes Appendix B, proving the sharp scalar filter bound $\sigma / (\sigma^2 + \lambda) \le 1 / (2\sqrt{\lambda})$, the spectral operator-norm bound $\|( \mathbf{B}^\top \mathbf{B} + \lambda I_k)^{-1}\mathbf{B}^\top\|_{\mathrm{op}} \le 1 / (2\sqrt{\lambda})$, constructive tightness on rank-one matrices $\sqrt{\lambda}\, e_0 e_0^\top$ for all $m, k \ge 1$, the uniform bound $\|\mathbf{w}^*\|_2 \le 1 / (2\sqrt{\beta})$ when $\lambda \ge \beta \|\mathbf{r}_t\|_2^2$, and the two-regime bound $\|\mathbf{w}^*\|_2 \le \min\{1 / (2\sqrt{\beta}),\, \|\mathbf{r}_t\|_2 / (2\sqrt{\epsilon})\}$ around the threshold $\|\mathbf{r}_t\|_2 = \sqrt{\epsilon / \beta}$.
  - **Analytical properties of benchmark forward models (`Papers/arxiv_2512_10325/Benchmarks.lean`)**: Formalizes the $2 \times 2$ ill-conditioned linear benchmark ($\det \mathbf{A} = -1$, unique root $\mathbf{x}_\star = (1, 1)^\top$, and a concrete strict-descent verification for `rsesStep`), $C^\infty$ smoothness, range bound $|\phi(s)| < 1$, exact derivative $\phi'(s) = (1 + s^2)^{-3/2} \in (0, 1]$, and strict monotonicity of the MLP activation $\phi(s) = s / \sqrt{1 + s^2}$, the stacked Tikhonov regression loss $\mathcal{L}(\boldsymbol{\theta}) = \|\hat y_{\boldsymbol{\theta}}(x) - y\|_2^2 + \frac{\lambda}{2}\|\boldsymbol{\theta}\|_2^2$, and the isometric property $\|\mathbf{B}_{\mathrm{w}} v\|_2 = \|v\|_2$ of the intact deconvolution weighting matrix.
- **Outside scope**: Empirical Monte Carlo trials, wall-clock timing comparisons, and numerical benchmark tables in Section 3, as well as the heuristic logarithmic probe-count rule $k = 4 + \lfloor 3 \log m \rfloor$ (noted in Section 2.2 as an empirical rule of thumb).

## Module Map

- [`Papers/arxiv_2512_10325/Basic.lean`](Papers/arxiv_2512_10325/Basic.lean): Residual energy, probe span, residual-difference matrix, Tikhonov subspace solve, and RSES iteration.
- [`Papers/arxiv_2512_10325/Descent.lean`](Papers/arxiv_2512_10325/Descent.lean): Appendix A subspace descent lemma and RSES descent corollaries.
- [`Papers/arxiv_2512_10325/RidgeBounds.lean`](Papers/arxiv_2512_10325/RidgeBounds.lean): Appendix B spectral operator-norm bound, rank-one sharpness witness, and adaptive ridge schedule bounds.
- [`Papers/arxiv_2512_10325/Benchmarks.lean`](Papers/arxiv_2512_10325/Benchmarks.lean): Section 3 analytical benchmark model properties and concrete strict-descent witness.
- `## Formalization Notes`: Formalization notes and statement discrepancies relative to `arXiv:2512.10325v1`.
