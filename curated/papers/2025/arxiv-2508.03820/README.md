# Bernoulli-LoRA: A Theoretical Framework for Randomized Low-Rank Adaptation (`arXiv:2508.03820v1`)

Lean 4 formalization of the mathematical theory in:

> Igor Sokolov, Abdurakhmon Sadiev, Yury Demidovich, Fawaz S Al-Qahtani, and Peter Richtárik,
> *Bernoulli-LoRA: A Theoretical Framework for Randomized Low-Rank Adaptation*,
> `arXiv:2508.03820v1` (https://arxiv.org/abs/2508.03820), 2025.

All declarations live inside `namespace Papers.arxiv_2508_03820` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical benchmark evaluations in
Section 8 and Appendix E are outside the mathematical scope of this formalization. Four minor
typographical discrepancies in statement formulas and stepsize bounds are documented with
counterexamples and amended theorems in `## Formalization Notes` and
`Papers/arxiv-2508.03820/ErrataCounterexamples.lean`.

## Overview of Formalized Results

The paper unifies randomized low-rank adaptation methods on matrix spaces
$\mathbb{R}^{m \times n}$ equipped with the Frobenius inner product
$\langle U, V \rangle = \operatorname{tr}(U^\top V)$. At each step $t$, a Bernoulli coin
$c_t \sim \operatorname{Bernoulli}(p)$ selects either a left-sketch projection
$H_{B^t} G^t = B^t ((B^t)^\top B^t)^\dagger (B^t)^\top G^t$ or a right-sketch projection
$G^t H_{A^t} = G^t (A^t)^\top (A^t (A^t)^\top)^\dagger A^t$ of a gradient estimator $G^t$, updating
$W^{t+1} = W^t - \gamma \widehat{G}^t$. Convergence rates are governed by the probability-weighted
spectral quantities
$\lambda_{\min}^p = p \lambda_{\min}(\mathbb{E}[H_B]) + (1 - p) \lambda_{\min}(\mathbb{E}[H_A])$
and
$\lambda_{\max}^p = p \lambda_{\max}(\mathbb{E}[H_B]) + (1 - p) \lambda_{\max}(\mathbb{E}[H_A])$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Sec. 5–7, App. A, App. D.1: Frobenius inner product, Moore–Penrose range projectors $H_B, H_A$, Rayleigh bounds, spectral quantities $\lambda_{\min}^p, \lambda_{\max}^p$, `ABC` / bounded-variance / dissimilarity assumptions | `Papers/arxiv-2508.03820/Defs.lean` | `leftProj`, `rightProj`, `matMinEig`, `matMaxEig`, `lambdaMinP`, `lambdaMaxP`, `ExpectedSmoothnessABC`, `BoundedVariance`, `FunctionDissimilarity` |
| Sec. 6–7, App. C.3 (Lemma 5): projected estimator $\widehat{G}^t$, Bernoulli-LoRA step, filtered conditional-expectation and unconditional descent | `Papers/arxiv-2508.03820/SmoothDescent.lean` | `projEstimator`, `bernoulliLoraStep`, `bernoulliBoolMeasure`, `condExp_bernoulliLora_descent_ae_le`, `integral_bernoulliLora_descent_le` |
| Sec. 7 Remark & App. B (Lemmas 1–2): orthogonal conjugation invariance and exact expected Gaussian projection eigenvalues $(r/m) I_m$, $(r/n) I_n$ | `Papers/arxiv-2508.03820/GaussianProjection.lean` | `eq_smul_one_of_orthogonal_conj_invariant`, `integral_leftProj_stdGaussianMatrix`, `integral_rightProj_stdGaussianMatrix`, `lambdaMinP_integral_stdGaussianMatrix_pos` |
| Sec. 7 & App. C.1.1–C.1.2 (Lemma 3, Theorems 1 & 9): quadratic sketch subproblem equivalence and `Bernoulli-LoRA-GD` convergence | `Papers/arxiv-2508.03820/GD.lean` | `leftSketchObj`, `leftSketchSol`, `rightSketchObj`, `rightSketchSol`, `smooth_left_right_sketch_eq`, `smooth_non_cvx`, `smooth_non_cvx_subproblem`, `smooth_pl`, `smooth_pl_subproblem` |
| App. C.1.3 (Lemma 4, Theorem 10): non-smooth convex subgradient subproblem reformulation and constant / optimal / Polyak stepsize rates | `Papers/arxiv-2508.03820/Nonsmooth.lean` | `nonsmooth_left_right_sketch`, `ExpectedProjectionIsScaling`, `nonsmooth_convergence_const`, `nonsmooth_convergence_const_opt`, `nonsmooth_convergence_polyak` |
| Sec. 7 & App. C.2 (Main Theorems 2 & 8; App. C.2 Theorems 11 & 12): `Bernoulli-LoRA-SGD` under expected smoothness (`ABC`) | `Papers/arxiv-2508.03820/SGD.lean` | `sgdWeight`, `weightedIndexMeasure`, `sgd_non_cvx`, `sgd_pl` |
| Joint non-vacuity witness for `Bernoulli-LoRA-SGD` on `Matrix (Fin 2) (Fin 2) ℝ` (`r = 1`, `p = 1/2`) | `Papers/arxiv-2508.03820/SGDWitness.lean` | `sgd_non_cvx_and_pl_joint_witness` |
| Sec. 7 & App. C.3 (Lemma 6, Main Theorem 3, App. C.3 Theorems 13 & 14): momentum variance reduction (`Bernoulli-LoRA-MVR`) | `Papers/arxiv-2508.03820/MVR.lean`, `Papers/arxiv-2508.03820/MVRPL.lean` | `mvrGradUpdate`, `mvr_est_error_le`, `mvr_non_cvx`, `mvr_non_cvx_main`, `mvr_pl` |
| Sec. 7 & App. C.4 (Lemma 7, Main Theorem 4, App. C.4 Theorems 15 & 16): finite-sum probabilistic gradient estimation (`Bernoulli-LoRA-PAGE`) | `Papers/arxiv-2508.03820/PAGE.lean` | `pageGradUpdate`, `page_est_error_le`, `page_non_cvx`, `page_pl` |
| Sec. 7 & App. D.1 (Lemma 8, Main Theorem 5, App. D.1 Theorems 17 & 18): distributed unbiased compressed gradient descent (`Fed-Bernoulli-LoRA-QGD`) | `Papers/arxiv-2508.03820/QGD.lean` | `qgdGradEstimator`, `qgd_expectedSmoothnessABC`, `qgd_non_cvx`, `qgd_pl` |
| Sec. 7 & App. D.2 (Lemma 9, Main Theorem 6, App. D.2 Theorems 19 & 20): distributed variance-reduced compression (`Fed-Bernoulli-LoRA-MARINA`) | `Papers/arxiv-2508.03820/MARINA.lean` | `marinaLocalGradUpdate`, `marinaServerStep`, `marina_est_error_le`, `marina_non_cvx`, `marina_pl` |
| Sec. 7 & App. D.3 (Lemma 10, Main Theorem 7, App. D.3 Theorems 21 & 22): distributed contractive error feedback (`Fed-Bernoulli-LoRA-EF21`) | `Papers/arxiv-2508.03820/EF21.lean` | `ef21LocalGradUpdate`, `ef21_avg_est_error_le`, `ef21_non_cvx`, `ef21_non_cvx_main`, `ef21_pl` |
| Counterexamples for all items in `## Formalization Notes` | `Papers/arxiv-2508.03820/ErrataCounterexamples.lean` | `erratum_page_non_cvx_app_b5`, `erratum_qgd_non_cvx_missing_L`, `erratum_qgd_pl_missing_delta_star`, `erratum_ef21_pl_stepsize_sign` |

## Formalization Notes

The notes below record mathematical discrepancies found while formalizing the compiled source of
*Bernoulli-LoRA: A Theoretical Framework for Randomized Low-Rank Adaptation* by Igor Sokolov,
Abdurakhmon Sadiev, Yury Demidovich, Fawaz S Al-Qahtani, and Peter Richtárik (`arXiv:2508.03820v1`,
`arXiv_p-lora.tex`). Each item below is accompanied by a
self-contained counterexample on genuine matrix and probability carriers in
`Papers/arxiv-2508.03820/ErrataCounterexamples.lean` and a sharp amended theorem proved under
standard Lean axioms.

---

### 1. Appendix C.4 Display for `Bernoulli-LoRA-PAGE` (`arXiv:2508.03820v1`, `arXiv_p-lora.tex` line 1788)

- **Source location (`arXiv:2508.03820v1`)**: Appendix C.4, Section C.4.1 Theorem 15
  (`arXiv_p-lora.tex`, lines 1784–1791), corresponding to Main Theorem 4 (line 426) and Table 1
  (line 152).
- **Note**: In Main Theorem 4 (line 426) and Table 1 (line 152, note `(2)`), the initial
  gradient-estimation error term is stated with `q` in the denominator:
  `(\mathcal{G}^0 / (q T)) * (\lambda_{\max}^p / \lambda_{\min}^p)`. In the Appendix C.4
  restatement (Theorem 15, line 1788), `q` is printed in the numerator instead:
  `q * (\|G^0 - \nabla f(W^0)\|_F^2 / T) * (\lambda_{\max}^p / \lambda_{\min}^p)`.
  Dividing the Lyapunov potential `\Phi_0 = f(W^0) - f^* + (\gamma \lambda_{\max}^p / (2 q)) \mathcal{G}^0`
  (line 1795) by `\gamma \lambda_{\min}^p T / 2` places `q` in the denominator, matching Main
  Theorem 4 and Table 1.
- **Lean counterexample**: `Papers.arxiv_2508_03820.erratum_page_non_cvx_app_b5`
  (`Papers/arxiv-2508.03820/ErrataCounterexamples.lean`), instantiated on `Matrix (Fin 2) (Fin 2) ℝ`
  with `N = 1` (indexing `f_0(W) = \|W\|_F^2 / 2` on `Fin 1`), `r = 2`, `B = A = 1`
  (`\lambda_{\min}^p = \lambda_{\max}^p = 1`), `L = 1`, `f^* = 0`, `q = 1 / 10`, `\gamma = 1 / 4`,
  `W^0 = 0`, `G^0 = E_{00}`, and `T = 4`.
- **Amended Lean theorem**: `Papers.arxiv_2508_03820.page_non_cvx`
  (`Papers/arxiv-2508.03820/PAGE.lean`), proving the Main Theorem 4 / Table 1 bound with `/ (q * T)`.

---

### 2. Missing Smoothness Factor `L` in `Fed-Bernoulli-LoRA-QGD` Non-Convex Bound (`arXiv:2508.03820v1`, lines 154, 437, 1953–1955)

- **Source location (`arXiv:2508.03820v1`)**: Main Theorem 5 (line 437), Appendix D.1 Theorem 17
  (lines 1951–1958, display line 1955; note that the source TeX reuses the duplicate label
  `th:B_LoRA_QGD` for both Main Theorem 5 and Appendix D.1 Theorem 17), and Table 1 (line 154, NC
  column).
- **Note**: Lemma 8 (statement lines 1923–1929; proof lines 1930–1949) establishes the ABC
  expected-smoothness inequality for the distributed compressed gradient estimator with constants
  `A_1 = L \omega / M`, `B_1 = 1`, and `C_1 = 2 L \omega \Delta^* / M`. Substituting `C_1` into the
  `\gamma L C_1 (\lambda_{\max}^p / \lambda_{\min}^p)` term of Main Theorem 2 (Appendix C.2 Theorem
  11) yields `(2 \gamma L^2 \omega \Delta^* / M) (\lambda_{\max}^p / \lambda_{\min}^p)`, whereas Main
  Theorem 5 (line 437), Appendix D.1 Theorem 17 (line 1955), and Table 1 (line 154) print a
  single factor of `L`: `(2 \gamma L \omega \Delta^* / M) (\lambda_{\max}^p / \lambda_{\min}^p)`.
  In addition, the Appendix D.1 restatement (Theorem 17, line 1953) omits the function
  dissimilarity assumption (present in Main Theorem 5, line 434), which defines `\Delta^*`.
- **Lean counterexample**: `Papers.arxiv_2508_03820.erratum_qgd_non_cvx_missing_L`
  (`Papers/arxiv-2508.03820/ErrataCounterexamples.lean`), instantiated on `Matrix (Fin 2) (Fin 2) ℝ`
  with `M = 2`, `r = 2`, `B = A = 1` (`\lambda_{\min}^p = \lambda_{\max}^p = 1`), `L = 10`,
  `f_0(W) = 5 \|W - E_{00}\|_F^2`, `f_1(W) = 5 \|W + E_{00}\|_F^2` (`f^* = 5`, `f_l^* = 0`,
  `\Delta^* = 5`), fair-coin sparsification (`\omega = 1`), `\gamma = 1 / 20`, `W^0 = 0`, and
  `T = 2`, giving `100 / 17 > 5 / 2`.
- **Amended Lean theorem**: `Papers.arxiv_2508_03820.qgd_non_cvx`
  (`Papers/arxiv-2508.03820/QGD.lean`), proving the bound with `2 * \gamma * L ^ 2 * \omega * \Delta^* / M`
  under `FunctionDissimilarity`.

---

### 3. Omitted Heterogeneity Factor `\Delta^*` in `Fed-Bernoulli-LoRA-QGD` PL Bound (`arXiv:2508.03820v1`, lines 154, 1964–1966)

- **Source location (`arXiv:2508.03820v1`)**: Appendix D.1 Theorem 18 (`arXiv_p-lora.tex`, lines
  1963–1969) and Table 1 (line 154, PŁ column).
- **Note**: Substituting `C_1 = 2 L \omega \Delta^* / M` from Lemma 8 into the
  `(\gamma L C_1 / \mu) (\lambda_{\max}^p / \lambda_{\min}^p)` neighborhood term of Main Theorem 8
  (Appendix C.2 Theorem 12) produces
  `(2 \gamma L^2 \omega \Delta^* / (\mu M)) (\lambda_{\max}^p / \lambda_{\min}^p)`. Appendix D.1
  Theorem 18 (line 1966) and Table 1 (line 154) omit the factor `\Delta^*` (and line 1964 omits
  the function dissimilarity assumption), printing
  `(2 \gamma L^2 / \mu) (\omega / M) (\lambda_{\max}^p / \lambda_{\min}^p)`,
  which fails to reflect `\Delta^* = f^* - \frac{1}{M}\sum_{l=1}^M f_l^*`: shifting individual
  local objectives `f_l` by constants (or separating their local minimizers) changes `\Delta^*`
  independently of `L`, `\mu`, `\omega`, and `M` (whereas rescaling `f_l` also scales `L` and `\mu`).
- **Lean counterexample**: `Papers.arxiv_2508_03820.erratum_qgd_pl_missing_delta_star`
  (`Papers/arxiv-2508.03820/ErrataCounterexamples.lean`), instantiated on `Matrix (Fin 2) (Fin 2) ℝ`
  with `M = 2`, `r = 2`, `B = A = 1` (`\lambda_{\min}^p = \lambda_{\max}^p = 1`), `L = 1`, `\mu = 1`,
  `f_0(W) = \|W - 10 E_{00}\|_F^2 / 2`, `f_1(W) = \|W + 10 E_{00}\|_F^2 / 2` (`f^* = 50`,
  `f_l^* = 0`, `\Delta^* = 50`), fair-coin sparsification (`\omega = 1`), `\gamma = 1`, `W^0 = 0`,
  and `T = 1`, giving `\mathbb{E}[f(W^1) - f^*] = 25 > 1`.
- **Amended Lean theorem**: `Papers.arxiv_2508_03820.qgd_pl`
  (`Papers/arxiv-2508.03820/QGD.lean`), restoring `\Delta^*` and `FunctionDissimilarity`.

---

### 4. Stepsize Upper Bound Sign in `Fed-Bernoulli-LoRA-EF21` PL Theorem (`arXiv:2508.03820v1`, lines 2225, 2245)

- **Source location (`arXiv:2508.03820v1`)**: Appendix D.3 Theorem 22 (`arXiv_p-lora.tex`, line
  2225) and its proof (line 2245).
- **Note**: Line 2241 bounds the gradient-error contraction coefficient in `\mathbb{E}[\Phi_{t+1}]`
  by `(1 + \sqrt{1 - \beta}) / 2`. For `(1 + \sqrt{1 - \beta}) / 2 \le 1 - \gamma \mu \lambda_{\min}^p`
  to hold (line 2247), the stepsize must satisfy
  `\gamma \le (1 - \sqrt{1 - \beta}) / (2 \mu \lambda_{\min}^p)`. Lines 2225 and 2245 print `+` in
  place of `-`: `\gamma \le (1 + \sqrt{1 - \beta}) / (2 \mu \lambda_{\min}^p)`.
- **Lean counterexample**: `Papers.arxiv_2508_03820.erratum_ef21_pl_stepsize_sign`
  (`Papers/arxiv-2508.03820/ErrataCounterexamples.lean`), instantiated on `Matrix (Fin 2) (Fin 2) ℝ`
  with `M = 1`, `r = 2`, `B = A = 1` (`\lambda_{\min}^p = \lambda_{\max}^p = 1`),
  `f_0(W) = \|W\|_F^2 / 2` (`L = 1`, `\mu = 1`, `f^* = 0`), deterministic contractive compressor
  `C(V) = (7 / 10) V` (`\beta = 91 / 100`, `\sqrt{1 - \beta} = 3 / 10`), `\gamma = 3 / 5 \le \min(7 / (7 + 3\sqrt{2}), 13 / 20)`,
  `W^0 = 0`, `G_0^0 = E_{00}`, and `T = 2`, giving `\mathbb{E}[f(W^2) - f^*] = 2178 / 15625 > 24 / 175 = (1 - \gamma \mu \lambda_{\min}^p)^2 \Phi_0`.
- **Amended Lean theorem**: `Papers.arxiv_2508_03820.ef21_pl`
  (`Papers/arxiv-2508.03820/EF21.lean`), proving linear convergence under
  `\gamma \le \min(1 / (L (1 + \sqrt{2 \lambda_{\max}^p (1 - \beta)} / (1 - \sqrt{1 - \beta}))), (1 - \sqrt{1 - \beta}) / (2 \mu \lambda_{\min}^p))`.

## Source & Attribution

- **Title**: *Bernoulli-LoRA: A Theoretical Framework for Randomized Low-Rank Adaptation*
- **Author(s)**: Igor Sokolov, Abdurakhmon Sadiev, Yury Demidovich, Fawaz S Al-Qahtani, Peter Richtárik
- **Copyright**: Copyright © 2025 Igor Sokolov, Abdurakhmon Sadiev, Yury Demidovich, Fawaz S Al-Qahtani, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03820 (`arXiv:2508.03820v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
