# Zero-shot Denoising via Neural Compression: Theoretical and Algorithmic Framework

Lean 4 formalization of the mathematical theory and algorithmic analysis of Ali Zafari, Xi Chen,
and Shirin Jalali, *Zero-shot Denoising via Neural Compression: Theoretical and algorithmic
framework* (`arXiv:2506.12693v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Ali Zafari, Xi Chen,
and Shirin Jalali, *Zero-shot Denoising via Neural Compression: Theoretical and algorithmic
framework* (`arXiv:2506.12693v1`), together with the corresponding Lean 4 counterexamples and
amended theorems in `namespace Papers.arxiv_2506_12693`.

---

### 1. Constants $(C_1, C_2)$ in Section 3, Theorem 2

- **Source location (`arXiv:2506.12693v1`)**: Section 3, Theorem 2 (`\label{thm:2}`, `main.tex`
  lines 321–326) and Appendix A.4 (`main.tex` lines 1274–1277, 1293, 1311).
- **Note**: Theorem 2 defines
  \[
    C_1 = \frac{x_{\max}^5}{x_{\min}^2}, \qquad
    C_2 = \frac{x_{\max}^2}{x_{\min}^3}\,\beta \sqrt{\frac{4}{\ln 2}}
      \left(\sqrt{1 + \eta} + \sqrt{\eta}\right)
  \]
  (where $\beta = \log(1 / x_{\min})$ is introduced in Appendix A.4, `main.tex` line 1293) and
  asserts that $\frac{1}{n}\|x - \hat{x}\|_2^2 \le C_1 \delta + C_2 \sqrt{\frac{R}{n\alpha}}$ with
  probability greater than $1 - 2^{-\eta R + 2}$. In Appendix A.4 (`main.tex` line 1276), applying
  Lemma 1 drops the factor $\frac{1}{2}$ from both sides of Lemma 1's quadratic
  KL bounds:
  \[
    \frac{x_{\min}^2}{2 x_{\max}^3} \alpha \|x - \hat{x}\|_2^2
      \le D_{\mathrm{KL}}(\mathrm{Poiss}(\alpha x) \,\|\, \mathrm{Poiss}(\alpha \hat{x})), \qquad
    D_{\mathrm{KL}}(\mathrm{Poiss}(\alpha x) \,\|\, \mathrm{Poiss}(\alpha \tilde{x}))
      \le \frac{x_{\max}^2}{2 x_{\min}^3} \alpha \|x - \tilde{x}\|_2^2.
  \]
  Dividing the resulting inequality
  $\frac{x_{\min}^2}{2 x_{\max}^3} \alpha \|x - \hat{x}\|_2^2 \le
  \frac{x_{\max}^2}{2 x_{\min}^3} \alpha \|x - \tilde{x}\|_2^2 + (t_1 + t_2)$ by
  $\frac{x_{\min}^2}{2 x_{\max}^3} \alpha n$ yields
  $C_1 = \frac{x_{\max}^5}{x_{\min}^5}$ (rather than $\frac{x_{\max}^5}{x_{\min}^2}$, which can be
  strictly less than $1$ on $(0, 1)$) and prefactor $\frac{2 x_{\max}^3}{x_{\min}^2}$ in $C_2$
  (rather than $\frac{x_{\max}^2}{x_{\min}^3}$).
- **Lean counterexample**: `Papers.arxiv_2506_12693.poissonMLDenoiser_printed_C1_counterexample`
  (`Papers/arxiv_2506_12693/PoissonMLDenoising.lean`) instantiates $n = 1$, $x_{\min} = 1/4$,
  $x_{\max} = 1/2$, non-singleton signal class $Q = \{3/8, 7/16\} \subset (1/4, 1/2)^1$, clean
  signal $x = 7/16 \in Q$, an injective $2^6$-codeword compression code at rate $R = 6$ with exact
  worst-case distortion $\delta = 1/256$ and all codewords in $(1/4, 3/8] \subset (1/4, 1/2)^1$,
  $\eta = 1/2 \in (0, 1)$, and $\alpha = 10^{12}$ under `poissonProductMeasure`. Because
  $x_{\max}^5 / x_{\min}^2 = 1/2 < 1$, the printed upper bound is strictly below $1/256 \le
  \frac{1}{1}\|x - \hat{x}(\omega)\|_2^2$ for every count outcome $\omega$, so the event holds with
  probability $0 < 1/2 = 1 - 2^{-\eta R + 2}$.
- **Amended theorems**: `Papers.arxiv_2506_12693.poisson_ml_denoising_error_bound` proves
  Theorem 2 with Lemma 1's constants $C_1 = x_{\max}^5 / x_{\min}^5$ (`poissonMLConst1`) and
  $C_2 = \frac{2 x_{\max}^3}{x_{\min}^2} \beta \sqrt{\frac{4}{\ln 2}}
  (\sqrt{1 + \eta} + \sqrt{\eta})$ (`poissonMLConst2`), and
  `Papers.arxiv_2506_12693.poisson_ml_denoising_sharp_error_bound` proves the tighter bound with
  $C_1^{\mathrm{sharp}} = x_{\max}^3 / x_{\min}^3$ and
  $C_2^{\mathrm{sharp}} = \frac{2 x_{\max}^2}{x_{\min}} \beta \sqrt{\frac{4}{\ln 2}}
  (\sqrt{1 + \eta} + \sqrt{\eta})$ obtained from sharp Taylor KL bounds.

---

### 2. Codebook Open-Box Membership in Section 3, Theorems 2 and 3

- **Source location (`arXiv:2506.12693v1`)**: Section 3 (`main.tex` line 249), Theorem 2
  (`\label{thm:2}`, `main.tex` lines 321–326), Theorem 3 (`\label{thm:4}`, `main.tex` lines
  329–335), Appendix A.4 (`main.tex` lines 1248–1294), and Appendix A.5 (`main.tex` lines
  1363–1370).
- **Note**: Section 3 (`main.tex` line 249) permits an arbitrary decoder map
  $g : \{1, \ldots, 2^R\} \to \mathbb{R}^n$, and Theorems 2 and 3 explicitly restrict signals
  $x \in \mathcal{Q}$ to $(x_{\min}, x_{\max})^n \subset (0, 1)^n$ without stating the same
  open-box condition on the codebook $\mathcal{C} = \{g(i) : i = 1, \ldots, 2^R\}$. Both proofs in
  Appendices A.4 and A.5 use $\mathcal{C} \subseteq (x_{\min}, x_{\max})^n$: Appendix A.4 evaluates
  $\log c_i$ and bounds $D_{\mathrm{KL}}(\mathrm{Poiss}(\alpha x) \,\|\, \mathrm{Poiss}(\alpha c))$
  and $|\log(1 / c_i)| \le \log(1 / x_{\min})$ for all $c \in \mathcal{C}$, and Appendix A.5 bounds
  $|c_i - x_i| \le x_{\max}$ and $\sum_{i=1}^n (c_i - x_i)^2 \alpha x_i \le n \alpha x_{\max}^3$
  for all $c \in \mathcal{C}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_12693.poissonMLDenoiser_unconstrained_codebook_counterexample`
    (`Papers/arxiv_2506_12693/PoissonMLDenoising.lean`) constructs on $n = 1$, $x_{\min} = 1/4$,
    $x_{\max} = 1/2$, non-singleton signal class $Q = \{3/8, 7/16\} \subset (1/4, 1/2)^1$, clean
    signal $x = 3/8 \in Q$, $\alpha = 1/1000$, and $\eta = 1/2 \in (0, 1)$ an injective
    $2^{30}$-codeword compression code with exact worst-case distortion $\delta = 1/256$ and
    strictly positive codewords in $(0, \infty)^1$ (including a codeword at $500$). Whenever
    $Y_0(\omega) \ge 1$, the Poisson ML loss is uniquely minimized at $500$, producing per-symbol
    MSE $> 249000$ (far above the amended Theorem 2 bound $< 15000$) and capping the success
    probability at $e^{-3/8000} \le 8000 / 8003 < 8191 / 8192 = 1 - 2^{-\eta R + 2}$.
  - `Papers.arxiv_2506_12693.poissonMSEDenoiser_unconstrained_codebook_counterexample`
    (`Papers/arxiv_2506_12693/PoissonMSEDenoising.lean`) constructs on $n = 1$, $x_{\min} = 1/4$,
    $x_{\max} = 1/2$, non-singleton signal class $Q = \{3/8, 7/16\} \subset (1/4, 1/2)^1$, clean
    signal $x = 3/8 \in Q$, $\alpha = 1/100$, and $\eta = 1/2 \in (0, 1)$ an injective
    $2^{24}$-codeword compression code with exact worst-case distortion $\delta = 1/256$ and
    strictly positive codewords in $(0, \infty)^1$ (including a codeword at $3/8 + 100$). Whenever
    $Y_0(\omega) \ge 1$, the normalized observation $Y_0(\omega)/\alpha \ge 100$ is strictly closer
    to $3/8 + 100$ than to every codeword $\le 3/8$, producing per-symbol MSE $10000$ and capping
    the success probability at $e^{-3/800} \le 800 / 803 < 1023 / 1024 = 1 - 2^{-\eta R + 2}$.
- **Amended theorems**: `Papers.arxiv_2506_12693.poisson_ml_denoising_error_bound` and
  `Papers.arxiv_2506_12693.poisson_mse_denoising_error_bound` include the explicit codebook
  hypothesis `hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c`, and
  `openBoxUniformCode_poissonMLDenoiser_error_bound` and
  `openBoxUniformCode_poissonMSEDenoiser_error_bound` instantiate both theorems on multi-codeword
  uniform scalar quantizers in $(x_{\min}, x_{\max})^n$ for arbitrary $n \ge 1$ and $m \ge 2$.

---

### 3. Cross-Term Prefactor and Outer Expectation in Section 4 Residual MSE Decompositions

- **Source location (`arXiv:2506.12693v1`)**: Section 4, Case I, Equation (10) (`main.tex` line
  446) and Case II, Equation (11) (`\eqref{eq:poiss-mse-decompose}`, `main.tex` lines 458–460).
- **Note**: In Equation (11) (`\eqref{eq:poiss-mse-decompose}`, `main.tex` line 459),
  expanding $\frac{1}{n}\mathbb{E}[\|(y/\alpha - x) + (x - \hat{x})\|_2^2]$ yields the cross term
  \[
    \frac{2}{n}\mathbb{E}\!\left[\left(\frac{y}{\alpha} - x\right)^\top (x - \hat{x})\right]
      = \frac{2}{n\alpha}\mathbb{E}\!\left[(y - \alpha x)^\top (x - \hat{x})\right],
  \]
  whereas the printed right-hand side writes $\frac{2}{n}\mathbb{E}[(y - \alpha x)^\top (x -
  \hat{x})]$ without the factor $\frac{1}{\alpha}$. In addition, both Equation (10) (`main.tex`
  line 446) and Equation (11) (`main.tex` line 459) write the middle term as
  $\frac{1}{n}\|x - \hat{x}\|_2^2$ without an outer expectation $\mathbb{E}[\cdot]$, although the
  denoised estimate $\hat{x}$ is a function of the random observation $y$.
- **Lean counterexample**:
  `Papers.arxiv_2506_12693.poisson_residual_mse_printed_cross_term_counterexample`
  (`Papers/arxiv_2506_12693/HyperparameterSelection.lean`) evaluates both sides on the Poisson
  probability space `poissonMeasure 1` with $n = 1$, $\alpha = 2$, clean signal $x_0 = 1/2 \in
  (1/4, 3/4)$ satisfying $\frac{1}{n}\sum_{i=1}^n x_i = 1/2$, $Y_0 \sim \mathrm{Poiss}(\alpha x_0)$,
  and unbiased estimator $\hat{x}(y) = y / \alpha$: the left-hand side
  $\frac{1}{n}\mathbb{E}[\|y/\alpha - \hat{x}\|_2^2]$ equals $0$ (matching the amended identity),
  whereas the printed right-hand side with prefactor $\frac{2}{n}$ evaluates to $-1/2 \ne 0$.
- **Amended theorems**: `Papers.arxiv_2506_12693.awgn_residual_mse_pointwise`,
  `Papers.arxiv_2506_12693.awgn_residual_mse_expectation`,
  `Papers.arxiv_2506_12693.poisson_residual_mse_pointwise`, and
  `Papers.arxiv_2506_12693.poisson_residual_mse_expectation` (together with bounded-estimator and
  codebook-valued specializations in `Papers/arxiv_2506_12693/HyperparameterSelection.lean`).

## Source & Attribution

- **Title**: *Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
- **Author(s)**: Ali Zafari, Xi Chen, Shirin Jalali
- **Copyright**: Copyright © 2025 Ali Zafari, Xi Chen, Shirin Jalali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12693 (`arXiv:2506.12693v1`); arXiv eess.IV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2506_12693` and depend solely on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Every mathematical definition, denoiser
formulation, concentration lemma, theorem, corollary, algorithm, and residual-risk identity in
Sections 3–4 and Appendix A of `arXiv:2506.12693v1` is formalized on canonical Euclidean,
Gaussian, Poisson, and Kullback–Leibler carriers:

- Euclidean signal vectors in $\mathbb{R}^n$: `EuclideanSpace ℝ (Fin n)`.
- Gaussian observation laws and sub-Gaussian concentration: `ProbabilityTheory.gaussianReal`,
  `ProbabilityTheory.HasSubgaussianMGF`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.iIndepFun`,
  and `MeasureTheory.Measure.pi`.
- Poisson count laws, moments, and moment-generating functions:
  `ProbabilityTheory.poissonMeasure` and `Po(ℝ, r)`.
- Measure-theoretic Kullback–Leibler divergence: `InformationTheory.klDiv` and `MeasureTheory.llr`.

Section 5 and Appendices B–D report empirical image-denoising experiments (Set11, Set13, Kodak24,
Mouse Nuclei, and PolyU datasets) and neural network hyperparameter tables, which contain no
additional mathematical theorems and are outside the scope of this formalization. Statement
discrepancies encountered in Theorems 2 and 3 and in Section 4's residual MSE identities are
documented with concrete counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2506.12693v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 3 (`sec:compression-denoising`, lines 248–283) | `Papers/arxiv_2506_12693/Defs.lean` | `perSymbolMSE`, `LossyCompressionCode`, general ML loss `nllLoss`, AWGN nearest-codeword denoiser (`eq:comp-denoiser-awgn`), Poisson ML denoiser (`eq:ML-Poiss`), Poisson normalized MSE denoiser (`eq:Poisson-MSE`), `InOpenBox`, and deterministic projection/quadratic lemmas |
| Section 3, Theorem 1 (`thm:1`, lines 290–296) & Appendix A.2 (lines 959–1043) | `Papers/arxiv_2506_12693/GaussianDenoising.lean` | `awgnObs`, `awgnErrorBound`, `awgn_denoising_error_bound`, `awgnDenoiser_error_bound`, and product-space instantiation `awgnDenoiser_error_bound_productMeasure` on `awgnProductMeasure` |
| Section 3, Corollary 1 (`cor:1`, lines 301–314) & Appendix A.3 (lines 1175–1231) | `Papers/arxiv_2506_12693/SparseGaussianDenoising.lean` | `kSparseUnitBox`, explicit $k$-sparse code `kSparseCompressionCode`, `sparse_awgn_error_bound`, `exists_kSparse_awgnDenoiser_error_bound`, and squared-MSE bound `sparse_awgn_perSymbolMSE_bound` |
| Appendix A.1, Lemma 1 (`lemma:1`, lines 843–848, 865–885) & Appendix A.4 (`eq:KL-Poiss`, `eq:Poiss-proof-step3`, lines 1246–1259) | `Papers/arxiv_2506_12693/PoissonKL.lean` | `poissonKL`, scalar and product-measure bridges to `InformationTheory.klDiv` (`toReal_klDiv_poissonMeasure`, `toReal_klDiv_pi_poissonMeasure_eq_poissonVecKL`), `poissonVecKL`, `poissonVecKL_le_of_poissonMLLoss_le`, `lemma1_poissonKL_bounds`, `lemma1_klDiv_poissonMeasure_bounds`, and vector/sharp KL bounds |
| Appendix A.1, Lemma 2 (`lemma:chernoff`, lines 850–863, 887–943) | `Papers/arxiv_2506_12693/PoissonChernoff.lean` | `poissonWeightedVar`, `maxAbsWeight`, `exp_sub_one_sub_le_div`, `mgf_weighted_sum_poisson`, `lemma2_poisson_chernoff_upper`, `lemma2_poisson_chernoff_lower`, and `lemma2_poisson_chernoff_abs` |
| Section 3, Theorem 2 (`thm:2`, lines 321–326) & Appendix A.4 (lines 1235–1319) | `Papers/arxiv_2506_12693/PoissonMLDenoising.lean` | `poissonObs`, `poissonProductMeasure`, multi-codeword uniform quantizer `openBoxUniformCode`, `poisson_ml_denoising_error_bound`, `poisson_ml_denoising_sharp_error_bound`, `openBoxUniformCode_poissonMLDenoiser_error_bound`, and counterexamples `poissonMLDenoiser_printed_C1_counterexample` and `poissonMLDenoiser_unconstrained_codebook_counterexample` |
| Section 3, Theorem 3 (`thm:4`, lines 329–335) & Appendix A.5 (lines 1324–1403) | `Papers/arxiv_2506_12693/PoissonMSEDenoising.lean` | `poissonMSEConst`, `poisson_mse_denoising_error_bound`, `poissonMSEDenoiser_error_bound`, `openBoxUniformCode_poissonMSEDenoiser_error_bound`, and counterexample `poissonMSEDenoiser_unconstrained_codebook_counterexample` |
| Section 4 (`sec:method`, lines 360–427: `eq:ZS0NCD-loss`, `eq:ZS0NCD-estimate`, Algorithm 1 `alg:lmbda-selection`) | `Papers/arxiv_2506_12693/ZeroShotMethod.lean` | `Image2D`, `validPatchCoords`, `extractPatch`, `zsncdPatchObjective`, `coveringPatches`, `card_coveringPatches_interior` ($|\mathcal{I}_{(i,j)}| = k^2$), `zsncdEstimate`, `zsncdEstimate_sub_sq_le`, `lambdaStep`, `lambdaSearch`, and feedback-coupled `lambdaSearchOfEstimator` |
| Section 4 (`par:setting-lambda`, lines 444–462 & Table 1: Equation (10), $\hat{\alpha}$, `eq:poiss-mse-decompose`) | `Papers/arxiv_2506_12693/HyperparameterSelection.lean` | `awgn_residual_mse_pointwise`, `awgn_residual_mse_expectation`, `poissonScaleEstimator`, `integral_poissonScaleEstimator`, `variance_poissonScaleEstimator`, `poisson_residual_mse_pointwise`, `poisson_residual_mse_expectation`, `poisson_residual_mse_leading_eq_one_div_two_alpha`, and counterexample `poisson_residual_mse_printed_cross_term_counterexample` |
