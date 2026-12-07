# Low-Rank Compression of Pretrained Models via Randomized Subspace Iteration (`arXiv:2604.02659v1`)

## Formalization Notes

No mathematical discrepancies were identified between the compiled source (`example_doublecolumn.tex` in `arXiv:2604.02659v1`) and the Lean 4 formalization.

### Minor Formalization Notes

- **Nonempty class index set**: The softmax map $\sigma_i(u) = e^{u_i} / \sum_{j=1}^C e^{u_j}$ implicitly assumes $C \ge 1$ classes so that the denominator is strictly positive; in Lean this is recorded explicitly via `[Nonempty ι]` / `[Nonempty m]`.
- **Zero-based singular value indexing**: In the paper's 1-based notation, singular values are indexed $s_1 \ge s_2 \ge \cdots \ge s_C \ge 0$, so the $(k + 1)$-st singular value $s_{k+1}$ corresponds to the 0-indexed `W.singularValue k` in Lean.
- **Economy SVD padding for arbitrary `k : ℕ`**: When constructing `LowRankSVDFactors`, if $k > D$ (outside the intended $k \le \min(C, D)$ regime), the economy factors `singularValues : Fin k → ℝ` and `vTilde : Matrix n (Fin k) ℝ` are zero-padded beyond index $D$ while `sTilde` and `vFull` preserve the full SVD of $Y^T$.

## Source & Attribution

- **Title**: *Low-Rank Compression of Pretrained Models via Randomized Subspace Iteration*
- **Author(s)**: Farhad Pourkamali-Anaraki
- **Copyright**: Copyright © 2026 Farhad Pourkamali-Anaraki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02659 (`arXiv:2604.02659v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This Lean 4 development formalizes the mathematical preliminaries, algorithm structure, and theoretical guarantees of Farhad Pourkamali-Anaraki, *"Low-Rank Compression of Pretrained Models via Randomized Subspace Iteration"* (`arXiv:2604.02659v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **`Papers.arxiv_2604_02659.SoftmaxJacobian`** (`Papers/arxiv_2604_02659/SoftmaxJacobian.lean`):
  - Exact Jacobian matrix $J_\sigma(u) = \mathrm{diag}(\sigma(u)) - \sigma(u)\sigma(u)^T$ (`softmaxJacobianMatrix`) of `Finset.univ.softmax` on `ι → ℝ`, entrywise partial derivatives $\partial \sigma_i(u)/\partial u_j = \sigma_i(u)(\delta_{ij} - \sigma_j(u))$ (`fderiv_softmax_coord_single`), and identification with the Fréchet derivative `Convexity.softmaxDerivCLM u` (`mulVec_softmaxJacobianMatrix`, `hasFDerivAt_softmax_matrix`).
  - Exact row $\ell^1$-norm formula $\sum_j |(J_\sigma(u))_{ij}| = 2\sigma_i(u)(1 - \sigma_i(u))$ (`sum_abs_softmaxJacobianMatrix_row`) and its uniform upper bound $1/2$ (`sum_abs_softmaxJacobianMatrix_row_le_half`).
  - Global $\ell^\infty$-Lipschitz bound $\|\sigma(v) - \sigma(u)\|_\infty \le \frac{1}{2}\|v - u\|_\infty$ (`norm_softmax_sub_le_half_norm_sub`, `abs_softmax_sub_le_half_norm_sub`).
- **`Papers.arxiv_2604_02659.SoftmaxPerturbation`** (`Papers/arxiv_2604_02659/SoftmaxPerturbation.lean`):
  - Logit perturbation bound $\|\widetilde{z}(x) - z(x)\|_\infty \le \|\widetilde{z}(x) - z(x)\|_2 \le R \|W - \widetilde{W}\|_2$ (`norm_linearLogits_sub_le_euclideanNorm`, `norm_linearLogits_sub_le_spectralNorm_mul`).
  - Main softmax perturbation theorem $\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} R \|W - \widetilde{W}\|_2$ (`norm_softmax_linearLogits_sub_le_on`, `norm_softmax_linearLogits_sub_le`) and per-class corollary $|\widetilde{p}_c(x) - p_c(x)| \le \frac{1}{2} R \|W - \widetilde{W}\|_2$ (`abs_softmax_linearLogits_sub_le`).
  - Truncated SVD specialization $\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} R s_{k+1}$ (`spectralNorm_sub_truncatedSVD`, `norm_softmax_truncatedSVD_sub_le`), Gaussian matrix measure `stdGaussianMatrixMeasure` and derived expectation link inequality $\mathbb{E}_\Omega\|\widetilde{p}_\Omega(x) - p(x)\|_\infty^2 \le \frac{1}{4} R^2 \mathbb{E}_\Omega\|W - \mathrm{rsiApprox}\,W\,k\,q\,\Omega\|_2^2$ (`integral_sq_norm_softmax_rsiApprox_sub_le_on`, `integral_sq_norm_softmax_rsiApprox_sub_le`), logarithmic-to-exponential RSI decay rate $E \le s_{k+1}^2 H^{1/(m - 1)} \to s_{k+1}^2$ as $m \to \infty$ (`rpow_bound_of_log_div_le`, `tendsto_rpow_inv_sub_one_atTop`), conditional softmax expectation bound under `TroppWebberRsiExpectedErrorBound` (`expected_softmax_bound_of_troppWebber`), and a concrete $2 \times 2$ intended-domain witness (`exists_softmaxPerturbation_fin2_witness`).
- **`Papers.arxiv_2604_02659.RandomizedSubspaceIteration`** (`Papers/arxiv_2604_02659/RandomizedSubspaceIteration.lean`):
  - Eckart–Young spectral optimality of `W.truncatedSVD k` (`eckartYoung_spectralNorm_le`, `eckartYoung_isMinOn_truncatedSVD`), factorized parameter count $(C + D)k$ (`compressedParamCount`), and target rank $k = \lceil \alpha \min(C, D) \rceil$ (`targetRank`).
  - Singular-value power amplification identities $W\omega = \sum_i (v_i^T\omega)s_i u_i$ (`mulVec_svd_eq_sum`) and $(W W^T)^{q-1} W \omega = \sum_i (v_i^T\omega) s_i^{2q-1} u_i$ (`gram_pow_mul_svd`, `gram_pow_mulVec_svd_eq_sum`), together with the standard normal law $\mathcal{N}(0, 1)$ of unit-vector projections of a standard Gaussian vector (`hasLaw_dotProduct_stdGaussian`).
  - Algorithm 1 (Randomized Subspace Iteration) and Section 2 RSVD: Gram–Schmidt column orthonormalization (`qrOrth`, `qrOrth_isOrthonormalCols`, `measurable_qrOrth`), $q$-step subspace iteration (`rsiStep`, `rsiLoop`), final SVD step $[\hat{U}, \widetilde{S}, \widetilde{V}] = \mathrm{svd}(Y_q^T)$ and $\widetilde{U} = X_q \hat{U}$ (`LowRankSVDFactors`, `rsiFactors`), rank-$k$ approximant `rsiApprox`, independent Section 2 RSVD (`rsvdFactors`, `rsvdApprox`) and equivalence with RSI at $q = 1$ (`rsiApprox_one_eq_rsvdApprox`), algebraic reduction $X_q Y_q^T$ (`rsiApprox_eq_mul_transpose`), orthogonal subspace projection form (`rsiApprox_eq_proj_mul`), rank bound $\le k$ (`rank_rsiApprox_le`), balanced $S^{1/2}$ factorization $\widetilde{W} = (\widetilde{U}\widetilde{S}^{1/2})(\widetilde{S}^{1/2}\widetilde{V}^T)$ (`rsiApprox_eq_leftHalfFactor_mul_rightHalfFactor`, `exists_factorization_rsiApprox`), and measurability / uniform spectral bound (`measurable_rsiApprox`, `spectralNorm_rsiApprox_le`).

## Conditional Hypotheses

- **`Papers.arxiv_2604_02659.TroppWebberRsiExpectedErrorBound`**: The external expected spectral error decay bound of Tropp and Webber (*"Randomized algorithms for low-rank matrix approximation: Design, analysis, and applications"*, `arXiv:2306.12418`, Theorem 9.1), invoked in the Remark of Section 3.2 (`example_doublecolumn.tex:466-479`, Eq. (3.14)) as $\log(\mathbb{E}_\Omega\|W - \mathrm{rsiApprox}\,W\,k\,q\,\Omega\|_2^2 / s_{k+1}^2) \le \frac{1}{m - 1}\log H$, is passed explicitly as a named `Prop` hypothesis to `Papers.arxiv_2604_02659.expected_softmax_bound_of_troppWebber`.

### Scope Notes

- All theorems in the formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the cited preprint bound (`arXiv:2306.12418`, Theorem 9.1) is recorded explicitly as a `Prop` hypothesis (`TroppWebberRsiExpectedErrorBound`).
- Section 4 reports empirical GPU benchmarks on pretrained VGG19 and ViT-B/32 weights over Imagenette, which are experimental evaluations rather than mathematical theorems.
