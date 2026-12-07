# `arXiv:2602.09127v1`: *Epistemic Throughput: Fundamental Limits of Attention-Constrained Inference*

## Source & Attribution

- **Title**: *Epistemic Throughput: Fundamental Limits of Attention-Constrained Inference*
- **Author(s)**: Lei You
- **Copyright**: Copyright © 2026 Lei You (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09127 (`arXiv:2602.09127v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All mathematical definitions, assumptions, lemmas, propositions, theorems, and corollaries of
Lei You, *Epistemic Throughput: Fundamental Limits of Attention-Constrained Inference*
(`arXiv:2602.09127v1`), together with non-vacuity witnesses on canonical probability spaces, are
formalized inside `namespace Papers.arxiv_2602_09127` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

Two statement discrepancies identified in the source manuscript are formally disproved and repaired
in place so that all downstream results (`thm:score-achievability`, `cor:tight-sqrt`) hold in
full; see [Formalization Notes](#formalization-notes):
1. **`prop:gaussian-tail` (`eq:gaussian-tail`)**: Base-2 vs. natural logarithm convention in the
   Gaussian tail-leverage asymptotic ($m_G(\alpha) \sim \sqrt{2\ln(1/\alpha)} = \sqrt{2\ln 2 \cdot \log_2(1/\alpha)}$).
2. **`asmp:weak-screening` (`eq:logit-local`)**: Bayes-consistent intercept calibration
   $s_\varepsilon = \mathrm{logit}(p) + O(\varepsilon^2)$ required for general prevalence $p \neq 1/2$
   (reducing to $s_\varepsilon = \mathrm{logit}(1/2) = 0$ when $p = 1/2$ and $\mu_G$ is symmetric).

The figures `fig:system_model` (`sections/system_model.tex`), `fig:JKB-scaling`
(`sections/theory.tex`), `fig:tail-leverage` (`sections/theory.tex`), and
`fig:finite-length-validation` (`sections/tight_region.tex:152-158`, plotting empirical simulation
data in `figures/05_finite_length_simulation_validation_facets.pdf`) are illustrative schematics
and empirical visualizations rather than mathematical theorems; every theoretical statement
depicted in those figures (`thm:ver-tradeoff`, `thm:score-achievability`, `cor:tight-sqrt`,
`prop:gaussian-tail`, `prop:pareto-tail`, `thm:tight-region`) is formalized below.

---

## Module Map

- [Papers/arxiv_2602_09127.lean](Papers/arxiv_2602_09127/): top-level export module re-exporting all 18 paper modules.
- [Defs.lean](Papers/arxiv_2602_09127/Defs.lean): base-2 Shannon entropy, mutual information, measurable predictors, Bayes
  log-loss, multi-decoder routing (`eq:risk-pop`), haystack screening/verification channels
  (`asmp:screening`, `asmp:verification-channel`, `eq:iver`, `asmp:public-artifacts`), budget
  policies (`def:budgets`), and decoupled claims (`asmp:decoupled-claims`).
- [OrderQuantiles.lean](Papers/arxiv_2602_09127/OrderQuantiles.lean): descending order statistics, top-$B$ sums and masks,
  upper-tail conditional means (`eq:tail-mean`), tail-leverage constant (`eq:cG`,
  `eq:haystack-rewrite`), expected shortfall equivalence, and quantile integral identity.
- [InformationTools.lean](Papers/arxiv_2602_09127/InformationTools.lean): explicit finite-target regular Bayesian posterior
  `bayesPosterior`, Gibbs log-loss optimality (`sections/system_model.tex:59`), mutual-information
  and chain-rule identities, Markov contraction, and binary-KL representation of $J = \mathrm{I}(T; Z)$.
- [ChannelEnrichment.lean](Papers/arxiv_2602_09127/ChannelEnrichment.lean): global-target and decoupled-claim reductions to
  `IsHaystackChannel`, and single-record Pinsker enrichment (`lem:enrichment`, `eq:enrichment`).
- [HaystackMarkov.lean](Papers/arxiv_2602_09127/HaystackMarkov.lean): conditional-independence log-loss contraction and
  single-record Markov chain property for haystack channels.
- [ConverseTradeoff.lean](Papers/arxiv_2602_09127/ConverseTradeoff.lean): universal log-loss converse for budget policies
  (`thm:ver-tradeoff`, `eq:ver-tradeoff`) and global/decoupled specializations.
- [Converse.lean](Papers/arxiv_2602_09127/Converse.lean): randomized kernel extension and outer bound (`cor:tight-sqrt` outer
  `eq:outer-sqrt`), plus minimum verification budget lower bound (`cor:ver-budget`, `eq:ver-budget`).
- [RoutingWitnesses.lean](Papers/arxiv_2602_09127/RoutingWitnesses.lean): multi-decoder capacity and risk optimality
  (`eq:risk-pop`) and concrete non-vacuous witnesses for `DecoderRouting`, `IsGlobalTargetChannel`,
  `IsDecoupledClaimChannel`, `IsHaystackChannel`, and `IsBudgetPolicy`.
- [TopScoreAsymptotics.lean](Papers/arxiv_2602_09127/TopScoreAsymptotics.lean): strong-law, in-probability, and $L^1$
  convergence of top-$\lfloor \alpha K \rfloor$ order-statistic averages (`lem:top-alpha`) and
  product-measure quantile limits.
- [TailLeverage.lean](Papers/arxiv_2602_09127/TailLeverage.lean): Gaussian upper-tail leverage asymptotics
  (`prop:gaussian-tail`, including natural-log, scaled base-2, and literal base-2 counterexample)
  and Pareto upper-tail leverage asymptotics (`prop:pareto-tail`, `eq:pareto-tail`).
- [BenchmarkModel.lean](Papers/arxiv_2602_09127/BenchmarkModel.lean): verification side-channel model
  (`asmp:verification-sidechannel`, `eq:Iver-bm`, `eq:risk-verified-bar`) and optimal hit-rate
  theorem (`thm:optimal-hitrate`, `eq:hit-rate-opt`).
- [BenchmarkRegion.lean](Papers/arxiv_2602_09127/BenchmarkRegion.lean): exact finite-blocklength risk-resource region
  converse, achievability, and characterization (`thm:tight-region`, `eq:Dstar-finite`).
- [BenchmarkAsymptotics.lean](Papers/arxiv_2602_09127/BenchmarkAsymptotics.lean): single-letter quantile integral limit
  (`cor:single-letter`, `eq:topB-quantile`, `eq:Dstar-single-letter`) and concrete benchmark
  non-vacuity witness.
- [SigmoidKLBounds.lean](Papers/arxiv_2602_09127/SigmoidKLBounds.lean): quantitative Taylor bounds (`eq:kl-taylor-app`),
  literal unshifted weak-screening predicate `IsUnshiftedWeakScreening`, near-zero obstruction for
  $p \neq 1/2$, and explicit `Uniform[-√3, √3]` counterexample.
- [WeakScreening.lean](Papers/arxiv_2602_09127/WeakScreening.lean): unique Bayes-consistent intercept
  `bayesConsistentIntercept`, quadratic deviation $|s_\varepsilon - \mathrm{logit}(p)| = O(\varepsilon^2)$,
  repaired `IsWeakScreeningRecord`, and cubic asymptotic expansion of `weakScreeningQuality`.
- [ScoreGain.lean](Papers/arxiv_2602_09127/ScoreGain.lean): exact decoupled information-gain decomposition and randomized
  kernel comparison showing optimality of deterministic top-$B$ score selection (`eq:gain-Iver-app`).
- [Achievability.lean](Papers/arxiv_2602_09127/Achievability.lean): weak-screening family achievability
  (`thm:score-achievability`, `eq:score-achievability`, `eq:cG`) and tight $\sqrt{J K B}$ scaling
  (`cor:tight-sqrt`, `eq:inner-sqrt`, `eq:outer-sqrt`).
- [GaussianWitness.lean](Papers/arxiv_2602_09127/GaussianWitness.lean): concrete non-vacuity construction inhabiting
  `WeakScreeningFamily` with $G \sim \mathcal{N}(0, 1)$ and $I_{\mathrm{ver}} = 1 > 0$ for every
  $p \in (0, 1)$.

---

## Correspondence to `arXiv:2602.09127v1`

| Source Label | Source Location | Lean Declaration(s) (`Papers.arxiv_2602_09127.*`) | Notes |
|---|---|---|---|
| `eq:risk-pop`, Gibbs opt. | `sections/system_model.tex:29-60` | `populationLogLossRisk`, `DecoderRouting.populationLogLossRisk_ge`, `sum_bayesLogLoss_div_le_populationLogLossRisk` | Also `exists_nontrivial_decoderRouting` |
| `asmp:screening`, `asmp:verification-channel`, `eq:iver`, `asmp:public-artifacts` | `sections/system_model.tex:66-121` | `IsScreeningRecord`, `IsVerificationChannel`, `verifInfo`, `IsHaystackChannel`, `IsGlobalTargetChannel` | `exists_nontrivial_haystack_witnesses` |
| `lem:enrichment`, `eq:enrichment` | `sections/theory.tex:22-34` | `enrichment_bound`, `enrichment_bound_det` | Via Pinsker + MI DPI |
| `def:budgets` | `sections/theory.tex:42-58` | `IsBudgetPolicy`, `IsRandomizedBudgetKernel`, `policyBayesRisk`, `kernelBayesRisk`, `minBayesRisk` | Randomized kernels & deterministic policies |
| `thm:ver-tradeoff`, `eq:ver-tradeoff` | `sections/theory.tex:60-73` | `ver_tradeoff`, `ver_tradeoff_globalTarget`, `ver_tradeoff_decoupledClaim`, `kernelBayesRisk_ver_tradeoff`, `minBayesRisk_ver_tradeoff` | Converse for all $(K, B)$ |
| `cor:ver-budget`, `eq:ver-budget` | `sections/theory.tex:82-97` | `ver_budget_lower_bound`, `minBayesRisk_ver_budget_lower_bound` | Quadratic inversion in $\sqrt{B}$ |
| `asmp:weak-screening`, `eq:logit-local` | `sections/theory.tex:117-130` | `IsWeakScreeningRecord`, `bayesConsistentIntercept`, `IsUnshiftedWeakScreening`, `not_exists_unshiftedWeakScreening_near_zero`, `exists_unshiftedWeakScreening_counterexample` | Case-1 repair documented in [Formalization Notes](#formalization-notes) |
| `eq:tail-mean` | `sections/theory.tex:142-151` | `tailMean`, `tailMeanRV`, `upperQuantileLevel`, `tailMean_eq_expectedShortfall` | Upper-tail conditional mean |
| `asmp:decoupled-claims` | `sections/theory.tex:153-160` | `IsDecoupledClaimChannel`, `IsDecoupledClaimChannel.toIsHaystackChannel` | Product claims across $K$ records |
| `thm:score-achievability`, `eq:score-achievability`, `eq:cG` | `sections/theory.tex:162-184` | `WeakScreeningFamily`, `leverageConst`, `score_achievability`, `minBayesRisk_score_achievability` | Plus `exists_gaussian_weakScreeningFamily` |
| `cor:tight-sqrt`, `eq:inner-sqrt`, `eq:outer-sqrt` | `sections/theory.tex:190-206` | `tight_sqrt_scaling`, `minBayesRisk_ver_tradeoff` | Joint $\varepsilon \to 0^+, K \to \infty$ |
| `eq:haystack-rewrite` | `sections/theory.tex:219-225` | `leverageConst_mul_sqrt_eq` | $\sqrt{\alpha}\,m_G(\alpha) \sqrt{JK/\alpha}$ |
| `prop:gaussian-tail`, `eq:gaussian-tail` | `sections/theory.tex:231-241` | `tendsto_tailMean_gaussianReal`, `tendsto_tailMeanRV_gaussian`, `tendsto_tailMean_gaussianReal_logb_two_scaled`, `tendsto_tailMean_gaussianReal_logb_two`, `not_tendsto_tailMean_gaussianReal_logb_two_one` | Case-1 log-base repair in [Formalization Notes](#formalization-notes) |
| `prop:pareto-tail`, `eq:pareto-tail` | `sections/theory.tex:246-261` | `tendsto_tailMeanRV_pareto`, `tendsto_tailMean_map_pareto` | For $\nu > 3$ |
| `rem:benchmark`, `asmp:verification-sidechannel`, `eq:Iver-bm`, `eq:risk-verified-bar` | `sections/theory.tex:273-278`, `sections/tight_region.tex:11-66` | `IsSideChannel`, `IsBenchmarkChannel`, `bmVerifInfo`, `IsExactBudgetPolicy`, `benchmarkVerifiedRisk` | Plus `exists_nontrivial_benchmark_witness` |
| `thm:optimal-hitrate`, `eq:hit-rate-opt` | `sections/tight_region.tex:70-81` | `topBScorePolicy`, `optimal_hitrate_le`, `optimal_hitrate_achieved` | Monotone $f(\eta) = \eta$ optimality |
| `thm:tight-region`, `eq:Dstar-finite` | `sections/tight_region.tex:99-111` | `benchmarkOptRisk`, `tight_region_converse`, `tight_region_achievable`, `isAchievableBenchmarkTriple_iff` | Exact $(K, B, D)$ region |
| `cor:single-letter`, `eq:topB-quantile`, `eq:Dstar-single-letter` | `sections/tight_region.tex:126-146` | `tendsto_topBSum_score_div_nat`, `tendsto_benchmarkOptRisk_single_letter` | Under continuous CDF of score $\eta(Z)$ |
| `lem:top-alpha` | `sections/appendices.tex:212-302` | `ae_tendsto_topBSum_div_floor`, `tendstoInMeasure_topBSum_div_floor`, `tendsto_l1_topBSum_div_floor`, `tendsto_integral_seq_topBSum_div_floor`, `tendsto_integral_pi_topBSum_div_floor` | A.s., in-measure, $L^1$, and expectation |

## Formalization Notes

This document records statement discrepancies identified in Lei You, *Epistemic Throughput:
Fundamental Limits of Attention-Constrained Inference* (`arXiv:2602.09127v1`), together with
formal disproofs under standard Lean axioms and exact repaired formalizations in
`namespace Papers.arxiv_2602_09127`.

---

### 1. `prop:gaussian-tail` (`eq:gaussian-tail`): Base-2 vs. Natural Logarithm Convention

- **Source locations**: `sections/theory.tex:11-12` (standing convention that `\log` denotes base-2
  logarithm and `\ln` denotes natural logarithm), `sections/theory.tex:231-241`
  (`prop:gaussian-tail`, `eq:gaussian-tail`), `sections/appendices.tex:9` (base-2 convention), and
  `sections/appendices.tex:529-538` (derivation of `eq:gaussian-tail`).
- **Discrepancy**: `eq:gaussian-tail` states that for $G \sim \mathcal{N}(0, 1)$, the upper-tail
  conditional mean $m_G(\alpha) := \mathbb{E}[G \mid G \ge Q_G(1 - \alpha)]$ satisfies
  $m_G(\alpha) = \sqrt{2 \log(1 / \alpha)} \, (1 + o(1))$ as $\alpha \to 0^+$. Under the paper's
  standing convention that `\log` denotes $\log_2$, this omits a factor of $\ln 2$ inside the
  square root: the proof in `sections/appendices.tex:529-538` applies $\log(e^{-q_\alpha^2 / 2}) =
  -q_\alpha^2 / 2$, which uses the natural logarithm $\ln$ rather than $\log_2$. Evaluated literally
  with $\log_2$, the ratio $m_G(\alpha) / \sqrt{2 \log_2(1 / \alpha)}$ converges to
  $\sqrt{\ln 2} \approx 0.83255 \neq 1$.
- **Formal disproof** (`Papers/arxiv_2602_09127/TailLeverage.lean`):
  - `Papers.arxiv_2602_09127.tendsto_tailMean_gaussianReal_logb_two` proves
    $\lim_{\alpha \to 0^+} m_G(\alpha) / \sqrt{2 \log_2(1 / \alpha)} = \sqrt{\ln 2}$.
  - `Papers.arxiv_2602_09127.not_tendsto_tailMean_gaussianReal_logb_two_one` proves
    `¬ Tendsto (fun α ↦ tailMean (gaussianReal 0 1) α / √(2 * Real.logb 2 (1 / α))) (𝓝[>] 0) (𝓝 1)`.
- **Repaired statements formalized** (`Papers/arxiv_2602_09127/TailLeverage.lean`):
  - Natural-logarithm form: $m_G(\alpha) / \sqrt{2 \ln(1 / \alpha)} \to 1$
    (`Papers.arxiv_2602_09127.tendsto_tailMean_gaussianReal`,
    `Papers.arxiv_2602_09127.tendsto_tailMeanRV_gaussian`).
  - Scaled base-2 logarithm form: $m_G(\alpha) / \sqrt{2 \ln 2 \cdot \log_2(1 / \alpha)} \to 1$
    (`Papers.arxiv_2602_09127.tendsto_tailMean_gaussianReal_logb_two_scaled`,
    `Papers.arxiv_2602_09127.tendsto_tailMeanRV_gaussian_logb_two_scaled`).

---

### 2. `asmp:weak-screening` (`eq:logit-local`): Log-Odds Intercept Calibration for $p \neq 1 / 2$

- **Source location**: `sections/theory.tex:117-130` (`asmp:weak-screening`, `eq:logit-local`).
- **Discrepancy**: Literally read, `asmp:weak-screening` stipulates a prevalence
  $p = \mathbb{P}(T = 1) \in (0, 1)$, a standardized continuous real random variable $G$
  ($\mathbb{E}[G] = 0$, $\mathbb{E}[G^2] = 1$, $\mathbb{E}[|G|^3] < \infty$), and an almost-sure
  log-odds identity (`eq:logit-local`)
  $$\ln \frac{\eta(Z)}{1 - \eta(Z)} = \ln \frac{p}{1 - p} + \varepsilon G, \qquad
    \eta(Z) := \mathbb{P}(T = 1 \mid Z).$$
  Because $\eta(Z) = \sigma(\mathrm{logit}(p) + \varepsilon G)$ a.s. implies
  $\mathbb{E}[\sigma(\mathrm{logit}(p) + \varepsilon G)] = \mathbb{E}[\eta(Z)] = p$, and the
  second derivative $\sigma''(\mathrm{logit}(p)) = p(1 - p)(1 - 2p)$ is nonzero whenever
  $p \neq 1 / 2$, second-order Taylor expansion gives
  $$\mathbb{E}[\sigma(\mathrm{logit}(p) + \varepsilon G)]
    = p + \frac{1}{2} p (1 - p) (1 - 2 p) \varepsilon^2 + O(\varepsilon^3) \neq p$$
  for every $p \in (0, 1) \setminus \{1 / 2\}$ and all sufficiently small $\varepsilon > 0$. Thus no
  joint distribution of $(T, Z, G)$ can simultaneously satisfy marginal prevalence $p \neq 1 / 2$,
  standardized moments for $G$, and literal `eq:logit-local` for small $\varepsilon > 0$.
- **Formal disproof** (`Papers/arxiv_2602_09127/SigmoidKLBounds.lean`):
  - `Papers.arxiv_2602_09127.IsUnshiftedWeakScreening` captures literal `eq:logit-local`.
  - `Papers.arxiv_2602_09127.integral_sigmoid_logit_ne_self_near_zero` and
    `Papers.arxiv_2602_09127.not_exists_unshiftedWeakScreening_near_zero` prove that for every
    $p \in (0, 1) \setminus \{1 / 2\}$ and every standardized score law $\mu_G$ with
    $\mathbb{E}[|G|^3] < \infty$, there exists $\varepsilon_0 > 0$ such that no $(P, T, Z, G)$ with
    $P_\# G = \mu_G$ satisfies `IsUnshiftedWeakScreening P T Z G p ε` for any
    $\varepsilon \in (0, \varepsilon_0)$.
  - `Papers.arxiv_2602_09127.exists_unshiftedWeakScreening_counterexample` gives an explicit
    continuous standardized witness $G \sim \mathrm{Uniform}[-\sqrt{3}, \sqrt{3}]$ at
    $(p, \varepsilon) = (1 / 4, 1 / 4)$ satisfying
    $\frac{1}{4} < \mathbb{E}[\sigma(\mathrm{logit}(1 / 4) + \frac{1}{4} G)]$, ruling out
    `IsUnshiftedWeakScreening` at $(1 / 4, 1 / 4)$.
- **Repaired formulation & preservation of downstream theorems**:
  - In `Papers/arxiv_2602_09127/WeakScreening.lean`,
    `Papers.arxiv_2602_09127.existsUnique_integral_sigmoid_eq` proves that for every $p \in (0, 1)$,
    $\varepsilon \in \mathbb{R}$, and probability law $\mu_G$, there exists a unique Bayes-consistent
    intercept $s_\varepsilon := \mathrm{bayesConsistentIntercept}\,\mu_G\,p\,\varepsilon$ satisfying
    $\int \sigma(s_\varepsilon + \varepsilon g)\,d\mu_G(g) = p$.
  - `Papers.arxiv_2602_09127.abs_bayesConsistentIntercept_sub_logit_le` proves
    $|s_\varepsilon - \mathrm{logit}(p)| \le C_s \varepsilon^2$ for small $\varepsilon$, and
    `Papers.arxiv_2602_09127.bayesConsistentIntercept_half_of_symmetric` /
    `isWeakScreeningRecord_iff_unshifted_of_half_symmetric` show that $s_\varepsilon = 0 =
    \mathrm{logit}(1 / 2)$ identically whenever $p = 1 / 2$ and $\mu_G$ is symmetric.
  - Using the Bayes-consistent weak-screening predicate `IsWeakScreeningRecord` and family
    `WeakScreeningFamily`, the weak-screening quality asymptotic (`screeningQuality_asymptotic`),
    Theorem 8 (`score_achievability`), and Corollary 9 (`minBayesRisk_score_achievability`,
    `tight_sqrt_scaling`) are proved in full in `Papers/arxiv_2602_09127/Achievability.lean`, and
    `Papers.arxiv_2602_09127.exists_gaussian_weakScreeningFamily`
    (`Papers/arxiv_2602_09127/GaussianWitness.lean`) constructs a genuine non-vacuous witness with
    $G \sim \mathcal{N}(0, 1)$ and $I_{\mathrm{ver}} = 1 > 0$ for every $p \in (0, 1)$.
