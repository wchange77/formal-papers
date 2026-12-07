# Compressing Large Language Models using Low Rank and Low Precision Decomposition

Lean 4 formalization of the theoretical results, algorithms, and approximation-error analysis of
`CALDERA` (`arXiv:2405.18886v1`).

## Formalization Notes

The notes below record five algebraic and dimensional discrepancies encountered while formalizing the
compiled LaTeX source of `arXiv:2405.18886v1` (`main.tex`), along with
the compiling Lean 4 counterexamples and amended theorems proved in `Papers/arxiv_2405_18886/`.

---

### 1. Transposition of SVD Factors Between Left- and Right-Multiplied Regression in Algorithm 2, Lemma C.2, and Lemma C.3

- **Source location (`arXiv:2405.18886v1`)**: §3 Algorithm 2 (`main.tex:530-536`), Appendix C.2
  Lemma C.2, and Appendix C.3 Lemma C.3 (`main.tex:1488-1565`).
- **Note**: Lemma 4.2 and Lemma B.1 solve the *left*-multiplied rank-constrained regression
  problem $\min_{\mathrm{rank}(\mathbf{Z}) \le k} \|\mathbf{X}\mathbf{Z} - \mathbf{Y}\|_{\mathrm{F}}^2$
  ($\mathbf{Z} \in \mathbb{R}^{d \times n}$) via
  $\mathbf{Z}_* = (\mathbf{V}\mathbf{I}_m\boldsymbol{\Sigma}^{-1}\grave{\mathbf{U}}\mathbf{I}_k)(\mathbf{I}_k^\top\grave{\boldsymbol{\Sigma}}\grave{\mathbf{V}}^\top)$,
  where $\mathbf{U}^\top\mathbf{Y} = \grave{\mathbf{U}}\grave{\boldsymbol{\Sigma}}\grave{\mathbf{V}}^\top$.
  In contrast, Algorithm 2, Lemma C.2, and Lemma C.3 analyze the *right*-multiplied objective
  $\|(\mathbf{L}\mathbf{R} - \mathbf{A})\mathbf{X}^\top\|_{\mathrm{F}}^2 = \|\mathbf{X}(\mathbf{R}^\top\mathbf{L}^\top - \mathbf{A}^\top)\|_{\mathrm{F}}^2$
  for $\mathbf{A} \in \mathbb{R}^{n \times d}$, $\mathbf{L} \in \mathbb{R}^{n \times k}$, and
  $\mathbf{R} \in \mathbb{R}^{k \times d}$. Initializing $\mathbf{R}_0 = \mathrm{Q}_{\mathrm{R}}(\mathbf{I}_k^\top\grave{\boldsymbol{\Sigma}}\grave{\mathbf{V}}^\top)$
  from the SVD $\mathbf{U}^\top\mathbf{X}\mathbf{A}^\top = \grave{\mathbf{U}}\grave{\boldsymbol{\Sigma}}\grave{\mathbf{V}}^\top \in \mathbb{R}^{m \times n}$
  yields a $k \times n$ matrix rather than a $k \times d$ matrix when $n \ne d$. Even in the square
  case $n = d = m = 2$, $k = 1$, $\mathbf{X} = \mathbf{I}_2$, and
  $\mathbf{A} = \begin{pmatrix} 0 & 4 \\ 1 & 0 \end{pmatrix}$ ($\sigma_1 = 4$, $\sigma_2 = 1$),
  $\mathbf{Z}_* = \mathbf{A}^\top \ne \mathbf{A}$ captures the trailing direction of $\mathbf{A}$
  rather than its leading singular component, incurring expected squared Frobenius error $> 15$,
  strictly exceeding $\sum_{i > 1} \sigma_i^2 + \epsilon = 2$ at $\epsilon = 1$ for all bit budgets
  $\mathrm{B}_{\mathrm{R}} \ge 3$ and $\mathrm{B}_{\mathrm{L}} \ge 1$. Correspondingly, in Lemma C.2
  and Lemma C.3, transposing the factors swaps the dynamic-range ($\mathrm{R}_{\mathrm{L}}$ vs.
  $\mathrm{R}_{\mathrm{R}}$) and bit-budget ($\mathrm{B}_{\mathrm{L}}$ vs. $\mathrm{B}_{\mathrm{R}}$)
  roles between the primary SVD factor and the secondary least-squares factor (with $\sqrt{n} + \sqrt{k}$
  in place of $\sqrt{d} + \sqrt{k}$ in Lemma C.2). Additionally, when $m < d$,
  $\mathbf{H} = \frac{1}{m}\mathbf{X}^\top\mathbf{X} \in \mathbb{R}^{d \times d}$ has rank at most
  $m < d$, so $\lambda_{\min}(\mathbf{H}) = 0$; the intended positive spectrum quantity for rectangular
  full-row-rank $\mathbf{X}$ in Lemma C.2 and Lemma C.3 is
  $\lambda_{\min}(\mathrm{rowGram}(\mathbf{X})) = \lambda_{\min}(\frac{1}{m}\mathbf{X}\mathbf{X}^\top)$,
  which coincides with $\lambda_{\min}(\mathbf{H})$ whenever $m = d$.
- **Compiling counterexample**: `Papers.arxiv_2405_18886.lplrFactorizeLiteral_counterexample` in
  `Papers/arxiv_2405_18886/LPLRFactorize.lean`.
- **Formalized statement**: Transposing $\mathbf{Z}_*$ gives the globally optimal rank-$k$ right-regression
  factorization $\widehat{\mathbf{A}}_* = \mathbf{Z}_*^\top = (\grave{\mathbf{V}}\grave{\boldsymbol{\Sigma}}^\top\mathbf{I}_k)(\mathbf{I}_k^\top\grave{\mathbf{U}}^\top\boldsymbol{\Sigma}^{-1}\mathbf{I}_m^\top\mathbf{V}^\top) \in \mathbb{R}^{n \times d}$.
  Initializing the primary SVD factor $\mathbf{L}_0 = \mathrm{Q}_{\mathrm{L}}(\grave{\mathbf{V}}\grave{\boldsymbol{\Sigma}}^\top\mathbf{I}_k) \in \mathbb{R}^{n \times k}$
  with dynamic range $\mathrm{R}_{\mathrm{L}} = \sigma_1$ and secondary least-squares factor
  $\mathbf{R}_0 = \mathrm{Q}_{\mathrm{R}}(\mathbf{L}_0^\dagger\mathbf{A}\mathbf{H}\mathbf{H}^\dagger) \in \mathbb{R}^{k \times d}$
  with dynamic range $\mathrm{R}_{\mathrm{R}} = \frac{2\sigma_1}{\sigma_k\sqrt{m\lambda_{\min}(\frac{1}{m}\mathbf{X}\mathbf{X}^\top)}}$
  preserves the average bit-budget of Theorem 4.1, yields the high-probability secondary-factor
  unsaturation bound of Lemma C.2 (`Papers.arxiv_2405_18886.measureReal_unsaturated_lplr_secondary_ge`),
  and yields the stated bound
  $\mathbb{E}\|(\mathbf{L}\mathbf{R} - \mathbf{A})\mathbf{X}^\top\|_{\mathrm{F}}^2 \le \sum_{i > k}\sigma_i^2 + \epsilon$
  for all $m \le d$ and all inner iteration counts $T_{\mathrm{in}} \ge 0$, proved in
  `Papers.arxiv_2405_18886.integral_lplrObjective_lplrFactorize_le` and
  `Papers.arxiv_2405_18886.integral_lplrObjective_lplrFactorize_le_posDef`.

---

### 2. Right Singular Matrix Factor in Case $m > d$ of `Lemma B.1`

- **Source location (`arXiv:2405.18886v1`)**: Appendix B Lemma B.1 (`main.tex:1162` Eq. (11) and
  `main.tex:1256-1257`).
- **Note**: In the $m > d$ branch of Eq. (11) and lines 1256–1257, the right factor of
  $\mathbf{Z}_*$ is written $(\mathbf{I}_k^\top\grave{\boldsymbol{\Sigma}}\mathbf{V}^\top)$ using the
  right singular matrix $\mathbf{V} \in O(d)$ of $\mathbf{X} \in \mathbb{R}^{m \times d}$ instead of
  the right singular matrix $\grave{\mathbf{V}} \in O(n)$ of
  $(\mathbf{U}\mathbf{I}_d)^\top\mathbf{Y} = \grave{\mathbf{U}}\grave{\boldsymbol{\Sigma}}\grave{\mathbf{V}}^\top \in \mathbb{R}^{d \times n}$.
  When $d \ne n$ the product $\grave{\boldsymbol{\Sigma}}\mathbf{V}^\top$ is non-conformable, and when
  $d = n = 2$, $m = 3$, $k = 1$ it fails to attain the minimum rank-$1$ regression residual.
- **Compiling counterexample**:
  `Papers.arxiv_2405_18886.exists_counterexample_lemma_b1_literal_transpose` in
  `Papers/arxiv_2405_18886/RankConstrainedRegression.lean`.
- **Formalized statement**: Replacing $\mathbf{V}^\top$ by $\grave{\mathbf{V}}^\top$ yields a rank-$\le k$
  global minimizer attaining the exact optimal value of Eq. (12), proved in
  `Papers.arxiv_2405_18886.rank_constrained_regression_gt`.

---

### 3. Prefactor $(n - k)$ vs. $n$ in the Marchenko–Pastur Trailing-Eigenvalue Integral

- **Source location (`arXiv:2405.18886v1`)**: Appendix C.4, proof of Theorem C.4 (`main.tex:1774-1776`,
  Eq. (25)).
- **Note**: In Eq. (25), the asymptotic sum of the smallest $n - k$ eigenvalues of
  $\frac{1}{d}\sum_{j=1}^d \boldsymbol{\eta}_j\boldsymbol{\eta}_j^\top \in \mathbb{R}^{n \times n}$ is
  approximated by $(n - k)\int_{\lambda_-}^q x f_{\mathrm{mp}}(x)\,dx$ with
  $q = F_{\mathrm{mp}}^{-1}(1 - k/n)$, rather than $n \int_{\lambda_-}^q x f_{\mathrm{mp}}(x)\,dx = n \int_0^{1 - k/n} F_{\mathrm{mp}}^{-1}(s)\,ds$.
  Because $\int_{\lambda_-}^q f_{\mathrm{mp}}(x)\,dx = 1 - k/n$ already accounts for the fraction
  $1 - k/n$ of trailing eigenvalues, multiplying by $n - k = n(1 - k/n)$ introduces a second factor
  of $(1 - k/n)$. At small aspect ratio $\gamma = n/d = 1/100$ ($n = 4, d = 400, k = 3, \Delta = 2, \tau^2 = 1$),
  the true Marchenko–Pastur trailing integral is at least $0.81$, exceeding
  $\frac{\Delta^2}{\pi}(1 - \frac{k}{n})(n - \frac{k}{2}) = \frac{5}{2\pi} < 0.80$.
- **Compiling counterexample**:
  `Papers.arxiv_2405_18886.mpTrailingTail_gt_paper_bound_small_aspect` in
  `Papers/arxiv_2405_18886/LDLQMarchenkoPastur.lean`.
- **Amended statements**:
  1. For **all** aspect ratios $\gamma = n/d > 0$ ($n, d \ge 1$, $k \le n$), omitting the duplicate
     $(1 - k/n)$ factor yields the universal bound
     $n \int_0^{1 - k/n} F_{\mathrm{mp}}^{-1}(s)\,ds \le \frac{\Delta^2}{\pi}(n - \frac{k}{2})$,
     proved in `Papers.arxiv_2405_18886.mpTrailingTail_le_universal` and
     `Papers.arxiv_2405_18886.caldera_mp_asymptotic_bound_universal`.
  2. At **unit aspect ratio** $\gamma = 1$ ($n = d$, matching the $n \approx d$ setting of Theorem 4.1),
     exact trigonometric evaluation of the Marchenko–Pastur cumulative distribution and first-moment
     integrals shows that the paper's formula
     $\frac{\Delta^2}{\pi}(1 - \frac{k}{n})(n - \frac{k}{2}) \le \frac{\Delta^2}{\pi} n (1 - \frac{k}{2n})^2$
     holds for all $0 \le k \le n$, proved in
     `Papers.arxiv_2405_18886.mpTrailingTail_le_unit_aspect` and
     `Papers.arxiv_2405_18886.caldera_mp_asymptotic_bound_unit_aspect`.

---

### 4. Exponent of $(m d)$ in Tradeoff Regime (ii)

- **Source location (`arXiv:2405.18886v1`)**: §4, Regime (ii) (`main.tex:615-619`).
- **Note**: Solving
  $\frac{4 n m d \lambda_{\max} \mathrm{R}^2}{\pi (2^{\mathrm{B}_{\mathrm{Q}}} - 1)^2}(1 - \frac{k}{2n})^2 \le \epsilon$
  for $k \le 2n$ gives
  $k \ge 2n - (2^{\mathrm{B}_{\mathrm{Q}}} - 1)\mathrm{R}^{-1}(\pi\epsilon)^{1/2}(m d \lambda_{\max})^{-1/2}\sqrt{n}$.
  Line 618 writes $(m d \lambda_{\max}^{-1/2})$ without the $-1/2$ exponent on $m d$. At
  $n = m = d = 4$, $k = 0$, $\mathrm{R} = 1$, $\mathrm{B}_{\mathrm{Q}} = 2$, $\mathbf{W} = \mathbf{0}$,
  $\mathbf{X} = 2\mathbf{I}_4$ ($\lambda_{\max} = 1$), and $\epsilon = 1/\pi$, the literal inequality
  $8 - 96 \le 0$ is satisfied, whereas both the Marchenko–Pastur bound ($\frac{265}{9\pi}$) and the
  exact expected `CALDERA` objective ($\frac{64}{9}$) strictly exceed $2\epsilon = \frac{2}{\pi}$.
- **Compiling counterexample**:
  `Papers.arxiv_2405_18886.not_caldera_regime_two_literal_exponent` in
  `Papers/arxiv_2405_18886/CalderaError.lean`.
- **Formalized statement**: Replacing $(m d \lambda_{\max}^{-1/2})$ by $(m d \lambda_{\max})^{-1/2}$
  ensures the $2\epsilon$ bound, proved in `Papers.arxiv_2405_18886.caldera_regime_two_le_two_eps`.

---

### 5. Omitted Diagonal Factor $D_{ii}$ and Positive-Semidefiniteness Hypothesis in `Lemma G.3`

- **Source location (`arXiv:2405.18886v1`)**: Appendix G.1 Lemma G.3 (`main.tex:2171-2192`).
- **Note**: Stated as a general linear-algebra lemma for a matrix $\mathbf{H} \in \mathbb{R}^{d \times d}$
  with unit upper-triangular LDL decomposition $\mathbf{H} = (\mathbf{M} + \mathbf{I})\mathbf{D}(\mathbf{M} + \mathbf{I})^\top$,
  Eq. (27) (`main.tex:2184`) expands $\mathbf{e}_j^\top\mathbf{H}\mathbf{e}_j$ as
  $D_{jj} + \sum_{i > j} M_{ji}^2$, omitting the factor $D_{ii}$ in the exact identity
  $\mathbf{e}_j^\top\mathbf{H}\mathbf{e}_j = D_{jj} + \sum_{i > j} D_{ii} M_{ji}^2$. Without assuming
  $\mathbf{H} \succeq \mathbf{0}$ (equivalently $D_{ii} \ge 0$ for all $i$), a negative diagonal entry
  $D_{ii} < 0$ ($i > j$) can make $\max_j D_{jj} > \lambda_{\max}(\mathbf{H})$, e.g. for $d = 2$,
  $M_{12} = 2$, $D = \mathrm{diag}(1, -10)$, where $D_{11} = 1 > \lambda_{\max}(\mathbf{H}) < 1$.
  (At every call site in the paper, the decomposition is applied to the positive semidefinite Gram
  matrix $m\mathbf{H} = \mathbf{X}^\top\mathbf{X} \succeq \mathbf{0}$, for which $D_{ii} \ge 0$ holds
  automatically.)
- **Compiling counterexample**:
  `Papers.arxiv_2405_18886.exists_not_ldl_diag_le_max_eigenvalue_of_not_posSemidef` in
  `Papers/arxiv_2405_18886/SpectralBounds.lean`.
- **Formalized statement**: Adding `H.PosSemidef` yields $D_{ii} \ge 0$ for all $i$
  (`Papers.arxiv_2405_18886.posSemidef_unitUpper_ldl_iff`), the exact diagonal expansion
  `Papers.arxiv_2405_18886.diag_unitUpper_ldl_eq`, and $\max_j D_{jj} \le \lambda_{\max}(\mathbf{H})$
  (`Papers.arxiv_2405_18886.ldl_diag_le_max_eigenvalue` and
  `Papers.arxiv_2405_18886.ldl_sup_diag_le_max_eigenvalue`).

## Source & Attribution

- **Title**: *Compressing Large Language Models using Low Rank and Low Precision Decomposition*
- **Author(s)**: Rajarshi Saha, Naomi Sagan, Varun Srivastava, Andrea J. Goldsmith, Mert Pilanci
- **Copyright**: Copyright © 2024 Rajarshi Saha, Naomi Sagan, Varun Srivastava, Andrea J. Goldsmith, Mert Pilanci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18886 (`arXiv:2405.18886v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Version**: `arXiv:2405.18886v1`
- **Formalized Content**: Every mathematical definition, optimization formulation, algorithm (`Alg. 1` `CALDERA` and `Alg. 2` `LPLRFactorize`), lemma, theorem, remark, bit-budget formula, and tradeoff regime in §2, §3, §4, Appendix B, Appendix C, Appendix E.5, and Appendix G, stated inside `namespace Papers.arxiv_2405_18886` on canonical `Matrix`, Euclidean singular-value/eigenvalue, Moore–Penrose pseudoinverse, Orlicz/sub-Gaussian, and Marchenko–Pastur measure carriers.
- **Out-of-Scope Material**: Empirical LLaMa-2, LLaMa-3, and Mistral-7B perplexity/accuracy tables, ablation plots, and GPU wallclock measurements in §5, Appendix E.1–E.4, Appendix E.6, Appendix F, and Appendix H, together with informal big-$O$ floating-point operation counts in Appendix D.
- **Shared Reusable Foundation**: Vershynin's sub-Gaussian Orlicz-to-MGF bridge, bounded random-variable $\psi_2$-norm bounds, and rectangular sub-Gaussian matrix spectral-norm tail inequality (Vershynin 2018, Proposition 2.5.2 and Theorem 4.4.5) are proved under standard Lean axioms in `PaperLib/Probability/RandomMatrix/SubgaussianSpectralNorm.lean`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2405.18886v1`) | Lean Module | Key Declarations (`Papers.arxiv_2405_18886`) |
|:--- |:--- |:--- |
| §2 Eq. (1), App. E.5, App. G.2 Lemma G.6 | `Papers/arxiv_2405_18886/Quantizer.lean` | `quantizerCodebook`, `logb_two_card_quantizerCodebook_le`, `IsMatrixUnsaturated`, `ditheredScalarQuantize`, `integral_ditheredScalarError_eq_zero`, `variance_ditheredScalarError_le`, `ditheredMatrixQuantize`, `avgBitsPerParam`, `avgBitsPerParamFineTuned` |
| App. G.1 Lemmas G.2–G.5 | `Papers/arxiv_2405_18886/SpectralBounds.lean` | `subgaussianNorm_le_div_log_two`, `exists_const_spectral_norm_subgaussian_matrix`, `spectral_norm_bounded_subgaussian_matrix_prob_ge`, `ldl_diag_le_max_eigenvalue`, `loewner_order_matrix_product`, `singularValues_add_ge_sub_opNorm`, `minSingularValue_add_ge` |
| §4.1 Lemma 4.2, App. B Lemma B.1, App. C.1, App. C.4, App. G.1 Lemma G.1 | `Papers/arxiv_2405_18886/RankConstrainedRegression.lean` | `calderaObjective`, `lplrObjective`, `scaledHessian`, `svdTruncate`, `eckart_young_mirsky_svd`, `rank_constrained_regression_le`, `rank_constrained_regression_right_le`, `rank_constrained_regression_gt`, `rank_constrained_regression_arbitrary_rank`, `leftFactorUpdate_isLeast`, `leftFactorUpdate_eq_hessian_inv`, `rightFactorUpdate_isLeast`, `rank_constrained_regression_posDef_cfcSqrt`, `rank_constrained_regression_posDef_spectral` |
| §3 Eq. (2), §4 Eq. (4), App. C.4 Eqs. (23)–(26) | `Papers/arxiv_2405_18886/LDLQMarchenkoPastur.lean` | `ldlqQuantize`, `ldlqQuantize_eq_fixed_point`, `ldlqQuantize_sub_eq_error_mul_inv`, `sq_singularValues_ldlq_mul_transpose_eq_eigenvalues₀`, `quip_expected_frobeniusNorm_sq_eq_sum_eigenvalues₀`, `eigenvalues₀_eta_diagonal_le_ldl_max_eigenvalue`, `quantile_scaledMarchenkoPasturMeasure_le`, `mpTrailingTail_le_universal`, `mpTrailingTail_le_unit_aspect` |
| §3 Alg. 2, App. C.2 Lemmas C.1 & C.2, App. C.3 Lemma C.3 | `Papers/arxiv_2405_18886/LPLRFactorize.lean` | `lplrFactorize`, `lplrObjective_lplrFactorize_le_init`, `isMatrixUnsaturated_lplr_primary`, `measureReal_unsaturated_lplr_secondary_ge`, `integral_lplrObjective_lplrFactorize_le`, `integral_lplrObjective_lplrFactorize_le_posDef` |
| §3 Alg. 1, §4 Theorem 4.1 & Regimes (i)–(ii), App. C.4 Theorem C.4 | `Papers/arxiv_2405_18886/CalderaError.lean` | `caldera`, `loraSplitFactors_mul_add_eq`, `caldera_formal_approx_error_le`, `caldera_formal_approx_error_le_posDef`, `caldera_expected_error_lt_quip`, `caldera_mp_asymptotic_bound_universal`, `caldera_mp_asymptotic_bound_unit_aspect`, `caldera_informal_mp_bound_unit_aspect`, `avg_lowRank_bit_budget_eq`, `caldera_regime_one_le_two_eps`, `caldera_regime_two_le_two_eps`, `exists_caldera_nonvacuous_witness_fin_two` |

Statement discrepancies identified during formalization, together with compiling counterexamples and amended statements, are documented in `## Formalization Notes`.
