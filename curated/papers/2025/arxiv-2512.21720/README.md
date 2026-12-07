# An Information Theoretic Perspective on Agentic System Design (`arXiv:2512.21720v1`)

Lean 4 formalization of the mathematical framework, Monte Carlo mutual information estimator bounds,
population InfoNCE bias and consistency analysis, and rate-distortion models in Shizhe He, Avanika
Narayan, Ishan S. Khare, Scott W. Linderman, Christopher Ré, and Dan Biderman, *"An Information
Theoretic Perspective on Agentic System Design"* (`arXiv:2512.21720v1`).

## Formalization Notes

The notes below record two statement discrepancies in the compiled preprint Shizhe He, Avanika Narayan,
Ishan S. Khare, Scott W. Linderman, Christopher Ré, and Dan Biderman, *"An Information Theoretic
Perspective on Agentic System Design"* (`arXiv:2512.21720v1`), together with their Lean 4
counterexamples on canonical discrete channels and repaired characterizations.

---

### 1. Off-Diagonal Likelihood Dominance Regime (`sections/preliminaries.tex`, lines 79–80)

- **Compiled source statement (`arXiv:2512.21720v1`, `sections/preliminaries.tex`, lines 79–80)**:
  In Section 2.2 (*Estimating mutual information*), immediately after defining
  $$\hat{I}(X; Z) = \frac{1}{NM} \sum_{i=1}^{N} \sum_{j=1}^{M} \left[ \log p(z_{ij} \mid x_i) - \log \left( \frac{1}{N} \sum_{l=1}^{N} p(z_{ij} \mid x_l) \right) \right],$$
  the text states:
  > "Note that $\hat{I}(X;Z) \leq \log(N)$, where the maximum is achieved when $p(z_{ij} | x_i) \gg p(z_{ij} | x_l)$ or $p(z_{ij} | x_i) \ll p(z_{ij} | x_l)$ for all $i,j$ and all $l \neq i$ (Appendix B.2)."
- **Note**:
  While the first regime $p(z_{ij} \mid x_i) \gg p(z_{ij} \mid x_l)$ for all $l \neq i$ (the sole
  regime stated in the proof in `sections/appendix.tex`, lines 109 and 118) approaches the upper
  bound $\log N$, the second disjunct $p(z_{ij} \mid x_i) \ll p(z_{ij} \mid x_l)$ for all $l \neq i$
  drives the empirical marginal $\frac{1}{N} \sum_{l=1}^N p(z_{ij} \mid x_l)$ strictly above
  $p(z_{ij} \mid x_i)$, forcing $\hat{I}(X; Z) < 0 < \log N$ for $N \ge 2$ and sending
  $\hat{I}(X; Z) \to -\infty$ as $p(z_{ij} \mid x_i) / p(z_{ij} \mid x_l) \to 0^+$.
- **Lean counterexample and adjusted formulation (`Papers/arxiv_2512_21720/MonteCarloEstimator.lean`)**:
  - **Counterexample**: `Papers.arxiv_2512_21720.erratum_preliminaries_offDiag_dominates_counterexample`
    evaluates the binary symmetric channel `binarySymmetricChannel (1 / 4)` on `Bool` with $N = 2$,
    $M = 1$, $x = (\mathrm{false}, \mathrm{true})$, and $z_{i,0} = \neg x_i$ (all in channel
    support with $p(z_{i,0} \mid x_i) = 1/4 < 3/4 = p(z_{i,0} \mid x_l)$ for $l \neq i$), proving
    $\hat{I}(X; Z) = -\log 2 < 0 < \log 2$; furthermore,
    `Papers.arxiv_2512_21720.tendsto_pmfMCMutualInfoEstimator_bsc_flipped_atBot` proves
    $\hat{I}(X; Z) \to -\infty$ as the crossover probability $\varepsilon \to 0^+$.
  - **Amended characterization**: `Papers.arxiv_2512_21720.mcMutualInfoEstimator_eq_log_iff`,
    `Papers.arxiv_2512_21720.log_sub_log_one_add_le_mcMutualInfoEstimator`, and
    `Papers.arxiv_2512_21720.exists_pos_channel_pmfMCMutualInfoEstimator_gt` prove that
    $\hat{I}(X; Z) = \log N$ holds if and only if $p(z_{ij} \mid x_l) = 0$ for all $l \neq i$, and
    that $\hat{I}(X; Z) \ge \log N - \log(1 + \varepsilon) \to \log N$ when
    $\sum_{l \neq i} p(z_{ij} \mid x_l) / p(z_{ij} \mid x_i) \le \varepsilon \to 0^+$ (aligned with
    `sections/appendix.tex`, lines 109–123), whereas
    `Papers.arxiv_2512_21720.mcMutualInfoEstimator_le_zero_of_diag_le_offDiag` and
    `Papers.arxiv_2512_21720.mcMutualInfoEstimator_lt_zero_of_diag_lt_offDiag` establish
    $\hat{I}(X; Z) \le 0$ (and $< 0 < \log N$ for $N \ge 2$) whenever off-diagonal likelihoods
    dominate.

---

### 2. Finite-Sample Downward Bias vs. Asymptotic Unbiasedness (`sections/introduction.tex`, line 18)

- **Compiled source statement (`arXiv:2512.21720v1`, `sections/introduction.tex`, line 18)**:
  In Section 1 (*Introduction*), the text states:
  > "While it is intractable to calculate MI between two token sequences linked via a nonlinear model, we develop a simple, unbiased estimator that can be computed via modern inference servers without requiring full vocabulary log probabilities."
- **Note**:
  Under i.i.d. context draws $x_1, \dots, x_N \sim p(x)$ and independent summary draws
  $z_{ij} \sim p(z \mid x_i)$ (`sections/preliminaries.tex`, lines 75–77), the positive context
  $x_i$ is included inside the $N$-sample empirical marginal
  $\hat{p}_x(z) = \frac{1}{N} \sum_{l=1}^N p(z \mid x_l)$, forming the multi-sample InfoNCE
  variational lower bound. By convexity of $-\log$ / positivity of Kullback–Leibler divergence, its
  finite-sample expectation satisfies the exact identity
  $$I(X; Z) - \mathbb{E}[\hat{I}_{N, M}(X; Z)] = \mathbb{E}_{x \sim p^{\otimes N}}\!\left[ D_{\mathrm{KL}}\bigl(\hat{p}_x \,\big\|\, p_Z\bigr) \right] \ge 0,$$
  which vanishes if and only if $I(X; Z) = 0$. Consequently, for every finite $N \ge 1$ and $M \ge 1$,
  $\hat{I}_{N, M}(X; Z)$ is strictly downward-biased whenever $I(X; Z) > 0$, and is *asymptotically*
  unbiased as $N \to \infty$.
- **Lean counterexample and adjusted formulation (`Papers/arxiv_2512_21720/EstimatorBias.lean`)**:
  - **Counterexample**: `Papers.arxiv_2512_21720.erratum_intro_unbiased_counterexample` evaluates
    the uniform distribution `PMF.uniformFintype Bool` and noiseless identity channel
    `fun b ↦ PMF.pure b` on `Bool` at $N = 2$ (for any $M \ge 1$), proving that
    $I_{\mathrm{nat}}(X; Z) = \log 2$ while the exact joint expectation of $\hat{I}_{2, M}(X; Z)$ is
    $(\log 2) / 2 < \log 2$.
  - **Amended characterization**:
    `Papers.arxiv_2512_21720.channelMutualInfoNat_sub_expectedPMFMCEstimator` and
    `Papers.arxiv_2512_21720.expectedPMFMCEstimator_eq_channelMutualInfoNat_iff` prove the exact
    KL bias decomposition and show that finite-$N$ unbiasedness holds if and only if
    $I_{\mathrm{nat}}(X; Z) = 0$, while
    `Papers.arxiv_2512_21720.channelMutualInfoNat_sub_expectedPMFMCEstimator_le_div_N` and
    `Papers.arxiv_2512_21720.tendsto_expectedPMFMCEstimator_atTop` prove the uniform finite-sample
    bias bound $I_{\mathrm{nat}}(X; Z) - \mathbb{E}[\hat{I}_N] \le (|Z| - 1)/N$ and asymptotic
    unbiasedness $\lim_{N \to \infty} \mathbb{E}[\hat{I}_N] = I_{\mathrm{nat}}(X; Z)$.

## Source & Attribution

- **Title**: *An Information Theoretic Perspective on Agentic System Design*
- **Author(s)**: Shizhe He, Avanika Narayan, Ishan S. Khare, Scott W. Linderman, Christopher Ré, Dan Biderman
- **Copyright**: Copyright © 2025 Shizhe He, Avanika Narayan, Ishan S. Khare, Scott W. Linderman, Christopher Ré, Dan Biderman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21720 (`arXiv:2512.21720v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations in `Papers/arxiv_2512_21720/` and `Papers/arxiv_2512_21720.lean` are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero unproved conjecture or preprint hypotheses.

This formalization covers all mathematical definitions, analytical identities, theorem statements,
and proofs in the compiled paper (`sections/preliminaries.tex` §2.2 and `sections/appendix.tex`
§B.2–B.3, §D.2.2), together with formalization notes and genuine-carrier counterexamples in
`## Formalization Notes` for two prose discrepancies (`sections/preliminaries.tex` line 80 and
`sections/introduction.tex` line 18). Empirical language-model benchmark evaluations (`LongHealth`,
`FinanceBench`, `QASPER`, `WildChat`, `FineWeb`, `DeepResearch Bench`), prompt templates, hardware
memory charts, approximate dense-transformer FLOP counts, and fitted logistic/linear regression
plots in Sections 3–4 and Appendices B.1 and C–E are empirical investigations outside theorem
scope.

## Module Map

- `Papers/arxiv_2512_21720/MonteCarloEstimator.lean` (`Papers.arxiv_2512_21720.MonteCarloEstimator`):
  - **Two-stage compressor–predictor Markov cascade (`sections/preliminaries.tex` §2.2)**:
    measure-theoretic data processing inequality `mutualInfo_compKernel_le` on
    `ProbabilityTheory.Kernel`, discrete channel composition `compDiscreteChannel`, KL and
    marginal-encoder expectation identities (`channelMutualInfoNat_eq_toReal_klDiv`,
    `channelMutualInfoNat_eq_sum_log_div_marginal`), and discrete data processing inequalities
    (`channelMutualInfoNat_compDiscreteChannel_le`, `channelMutualInfo_compDiscreteChannel_le`).
  - **Monte Carlo mutual information estimator (`sections/preliminaries.tex` §2.2)**:
    leave-one-in plug-in estimator `mcMutualInfoEstimator`, `PMF` channel specialization
    `pmfMCMutualInfoEstimator`, query-conditioned `condMCMutualInfoEstimator`, and zero-clipped
    `clippedMCMutualInfoEstimator` (with finite-sample negative realization witness
    `exists_pmfMCMutualInfoEstimator_neg`).
  - **Samplewise upper bound and tightness (`sections/appendix.tex` §B.2)**:
    samplewise bound $\hat{I}(X; Z) \le \log N$ across arbitrary (possibly infinite) context and
    summary alphabets (`mcMutualInfoEstimator_le_log`, `pmfMCMutualInfoEstimator_le_log`,
    `clippedMCMutualInfoEstimator_le_log`), log-sum-exp shift decompositions
    (`sum_eq_exp_mul_sum_exp_sub`, `mcMutualInfoEstimator_eq_log_sub_avg_log_sum_exp`,
    `mcMutualInfoEstimator_eq_log_sub_avg_log_one_add`), exact equality characterization
    (`mcMutualInfoEstimator_eq_log_iff`, `pmfMCMutualInfoEstimator_idChannel_eq_log`),
    quantitative $\varepsilon$-tightness (`log_sub_log_one_add_le_mcMutualInfoEstimator`), supremum
    attainment over strictly positive channels (`exists_pos_channel_pmfMCMutualInfoEstimator_gt`),
    and off-diagonal dominance bounds and counterexamples
    (`mcMutualInfoEstimator_lt_zero_of_diag_lt_offDiag`,
    `erratum_preliminaries_offDiag_dominates_counterexample`,
    `tendsto_pmfMCMutualInfoEstimator_bsc_flipped_atBot`).
- `Papers/arxiv_2512_21720/EstimatorBias.lean` (`Papers.arxiv_2512_21720.EstimatorBias`):
  - **Population expectation and multi-sample InfoNCE sandwich (`sections/preliminaries.tex` §2.2,
    `sections/introduction.tex`)**: empirical marginal `empMarginal`, population expectation
    `expectedPMFMCEstimator`, exact $M$-invariance identity
    `sum_joint_pmfMCMutualInfoEstimator_eq_expectedPMFMCEstimator`, conditional KL formula
    `expectedPMFMCEstimator_eq_sum_avg_discreteKLDiv`, nonnegativity
    `expectedPMFMCEstimator_nonneg`, exact finite-$N$ KL bias decomposition
    `channelMutualInfoNat_sub_expectedPMFMCEstimator`, and InfoNCE lower/upper bounds
    (`expectedPMFMCEstimator_le_channelMutualInfoNat`, `expectedPMFMCEstimator_le_log`).
  - **Finite-sample bias characterization and asymptotic consistency**: exact characterization
    `expectedPMFMCEstimator_eq_channelMutualInfoNat_iff` ($\mathbb{E}[\hat{I}_N] = I(X; Z) \iff
    I(X; Z) = 0$), explicit uniform bias rate
    `channelMutualInfoNat_sub_expectedPMFMCEstimator_le_div_N` ($\le (|Z| - 1)/N$), asymptotic
    consistency `tendsto_expectedPMFMCEstimator_atTop` as $N \to \infty$, and `Bool` counterexample
    `erratum_intro_unbiased_counterexample`.
- `Papers/arxiv_2512_21720/RateDistortion.lean` (`Papers.arxiv_2512_21720.RateDistortion`):
  - **Bit efficiency and classification distortion (`sections/preliminaries.tex` §2.2)**:
    `informationRate`, `channelBitEfficiency`, `channelNatEfficiency`, query-conditioned
    `condBitEfficiency` (`condBitEfficiency_nonneg`, `condBitEfficiency_comm`), `accuracyDistortion`,
    `channelAccuracy`, exact identity `accuracyDistortion_channelAccuracy_eq_expectedDistortion`
    with Hamming distortion, and Shannon rate-distortion converse bounds
    (`rateDistortion_hamming_le_channelMutualInfoNat_of_le`,
    `rateDistortion_hamming_div_le_channelBitEfficiency`).
  - **Semantic cosine distortion (`sections/appendix.tex` §D.2.2)**: `cosineDistortion` on general
    real inner product spaces with Cauchy–Schwarz $[0, 2]$ bounds, positive scale invariance,
    unit-sphere squared-Euclidean identity `cosineDistortion_eq_norm_sub_sq_div_two`, and positive
    collinearity characterization `cosineDistortion_eq_zero_iff`.
  - **Gaussian rate-distortion and offset exponential decay (`sections/appendix.tex` §B.3)**:
    `gaussianRateDistortion`, `gaussianDistortionRate`, two-sided inversion
    (`gaussianDistortionRate_gaussianRateDistortion`,
    `gaussianRateDistortion_gaussianDistortionRate`), 1D Gaussian differential-entropy grounding
    `gaussianRateDistortion_eq_sub_shannonDiffEntropy`, and `offsetExpDistortion` monotonicity,
    convexity, floor bound, and $R \to +\infty$ convergence (`tendsto_offsetExpDistortion_atTop`,
    `sInf_image_Ici_offsetExpDistortion`).
- `Papers/arxiv_2512_21720.lean` (`Papers.arxiv_2512_21720`):
  - Public re-exports, unified end-to-end bottleneck and Monte Carlo rate chain
    `compressor_predictor_bottleneck_and_mc_rate`, and concrete noisy cascade witness
    `exists_nontrivial_compressor_predictor_pipeline`.
