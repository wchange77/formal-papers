# Dependency Triad: A Metric to Quantify the Dependencies Between Attributes for Local Differential Privacy

Lean 4 formalization of the mathematical theory in *Dependency Triad: A Metric to Quantify the
Dependencies Between Attributes for Local Differential Privacy* (`arXiv:2608.03737v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled source of `arXiv:2608.03737v1`
(*Dependency Triad: A Metric to Quantify the Dependencies Between Attributes for Local
Differential Privacy*, by Sandaru Jayawardana, Sennur Ulukus, Ming Ding, and Kanchana
Thilakarathna). Each item includes a compiling Lean counterexample on strictly positive discrete
Markov kernels satisfying all standing assumptions of the paper, together with the repaired
theorem proved in this formalization.

### 1. Missing Logarithm in the Definition of $\hat{\alpha}$ (Theorem 4.8, Definition 5.1, Appendix J)

- **Compiled source location (`arXiv:2608.03737v1`)**:
  - Theorem 4.8 (`paper/4-methodology.tex:276`),
  - Definition 5.1, Equation (15) (`paper/5-dependency_budget.tex:15`),
  - Appendix J (`main.tex:668`, proof of Theorem 4.8).
- **Note**: The three display equations write
  $$\hat{\alpha} = \max_{\hat{x} \in \hat{\mathcal{X}},\, x, x' \in \mathcal{X}_k,\,
    p(\hat{x}\mid x') - \Delta_{\hat{x}, x'} > 0}
    \frac{\min\{1,\, p(\hat{x}\mid x) + \Delta_{\hat{x}, x}\}}
    {p(\hat{x}\mid x') - \Delta_{\hat{x}, x'}},$$
  omitting $\ln$, whereas Equation (11) (`paper/4-methodology.tex:128`) and Algorithm 1 line 12
  (`paper/algo_alpha_beta_delta.tex:30`, citing Eq. (15)) take the natural logarithm
  $\ln \frac{\min(1, g + \Delta_{\hat{x}, x})}{g' - \Delta_{\hat{x}, x'}}$. Without $\ln$, even
  at zero uncertainty $\Delta = 0$ on a strictly positive conditional distribution $P_K$, the
  formula yields the un-logged maximum likelihood ratio $e^{\alpha}$ rather than $\alpha$,
  disagreeing with Algorithm 1 and Equation (11).
- **Lean counterexample**: `Papers.arxiv_2608_03737.counterexample_thm48_missing_log` in
  `Papers/arxiv_2608_03737/UncertaintyAlgorithms.lean` constructs the strictly positive Markov
  kernel $P_K = ((3/4, 1/4), (1/4, 3/4))$ on `Fin 2 → Fin 2 → ℝ` with $\Delta = 0$ and proves
  `uncertaintyAlphaRatio P_K 0 = 3 ≠ Real.log 3 = uncertaintyAlpha P_K 0`.
- **Formalized statement**: `uncertaintyAlpha P_K Δ := Real.log (uncertaintyAlphaRatio P_K Δ)` in
  `Papers/arxiv_2608_03737/DistributionalUncertainty.lean`, matching Algorithm 1 line 12 and
  recovering Equation (11) at $\Delta = 0$.

### 2. Unclamped $\hat{\delta} \ge 1$ and the $\hat{\delta} = 1$ Boundary in Theorem 4.8 and Definition 5.1

- **Compiled source location (`arXiv:2608.03737v1`)**:
  - Theorem 4.8 (`paper/4-methodology.tex:272-281`),
  - Definition 5.1 (`paper/5-dependency_budget.tex:12-20`, displays for $\hat{\beta}$ and
    $\hat{\delta}$),
  - Appendix J (`main.tex:673-679`, proof of Theorem 4.8).
- **Note**:
  1. Unlike Algorithm 1 line 16 (`paper/algo_alpha_beta_delta.tex:35`), which clamps
     $\delta \gets \min(1, \max(\delta, \overline{\delta}))$, Theorem 4.8, Definition 5.1, and
     Appendix J define
     $$\hat{\delta} = \max_{x, x' \in \mathcal{X}_k}
       \sum_{\hat{x} \in \hat{\mathcal{X}},\, p(\hat{x}\mid x') - \Delta_{\hat{x}, x'} \le 0}
       \bigl(p(\hat{x}\mid x) + \Delta_{\hat{x}, x}\bigr)$$
     without clamping to $[0, 1]$ or requiring $\hat{\delta} < 1$. When $\hat{\delta} > 1$, the
     rational argument
     $\frac{1 + \hat{\phi} + e^{\hat{\alpha}}(-1 + \hat{\delta}) - 2\hat{\delta}}
     {1 + (-1 + \hat{\phi}) e^{\hat{\alpha}} - \hat{\delta}}$ of $\ln$ in $\hat{\beta}$ can
     become strictly negative, leaving $\hat{\beta}$ undefined in $\mathbb{R}$.
  2. Even after clamping $\hat{\delta}$ to $\min(1, \hat{\delta}_{\mathrm{raw}}) = 1$ (as in
     Algorithm 1 line 16), if $\hat{\delta} = 1$ and $\hat{\phi} < 1$, then
     $\hat{\beta} = -\hat{\alpha}$ makes both the numerator and denominator of the second branch of
     Equation (14) (and the same second-branch formula in Corollary 4.6 and Algorithm 2) vanish
     simultaneously ($0 / 0$) whenever $e^{\hat{\alpha}} - 1 - (e^\varepsilon - 1) \ge 0$ (i.e.,
     $0 \le \varepsilon \le \hat{\alpha}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2608_03737.counterexample_thm48_unclamped_delta_neg_log_arg` in
    `Papers/arxiv_2608_03737/UncertaintyAlgorithms.lean` exhibits strictly positive Markov kernels
    $P_K = ((7/10, 3/10), (3/10, 7/10))$ and $P_A = ((4/5, 1/5), (1/5, 4/5))$ with
    $\Delta \equiv 2/5 \ge |P_A - P_K|$, where `uncertaintyDeltaRaw P_K Δ = 11/10 > 1`,
    `uncertaintyPhi P_K Δ = 1`, `uncertaintyAlpha P_K Δ = Real.log (10/3)`, and the logarithm
    argument of $\hat{\beta}$ equals $-4/3 < 0$ (and is also strictly negative for the un-logged
    `uncertaintyAlphaRatio`).
  - `Papers.arxiv_2608_03737.counterexample_thm48_clamped_delta_one_singular` exhibits
    $P_K = ((7/10, 3/10), (3/10, 7/10))$ with $\Delta(\cdot, 0) = 3/10, \Delta(\cdot, 1) = 1/10$,
    where clamped $\hat{\delta} = 1$, $\hat{\alpha} = \ln 4$, $\hat{\phi} = 3/5$,
    $\hat{\beta} = -\ln 4$, and at $\varepsilon = \ln 2$ (where the second branch condition holds
    strictly: $e^{\hat{\alpha}} - 1 - \hat{\delta}(e^\varepsilon - 1) = 2 > 0$) both numerator and
    denominator of the second branch equal $0$.
- **Amended statements**:
  - When $\hat{\alpha} > 0$ and $\hat{\delta}_{\mathrm{raw}} < 1$,
    `uncertainty_limitCalibratedBeta_denom_neg` proves unconditionally that the denominator
    $1 + (-1 + \hat{\phi}) e^{\hat{\alpha}} - \hat{\delta} < 0$ (and hence the numerator is also
    strictly negative, so $\hat{\beta} \in \mathbb{R}$ is well-defined), and
    `optimalCPL_le_uncertainty_dependencyTriadCPL` proves
    $\mathrm{CPL}^\star(P_A, \varepsilon) \le \mathrm{dependencyTriadCPL}(\hat{\alpha}, \hat{\beta}, \hat{\delta}, \varepsilon)$
    for every $P_A$ within uncertainty $\Delta$ of $P_K$ and every $\varepsilon \ge 0$.
  - When $\hat{\delta}_{\mathrm{raw}} \ge 1$ (so clamped $\hat{\delta} = 1$),
    `optimalCPL_le_eps_of_uncertaintyDelta_eq_one` proves the direct first-branch bound
    $\mathrm{CPL}^\star(P_A, \varepsilon) \le \ln(1 + \hat{\delta}(e^\varepsilon - 1)) = \varepsilon$.

### 3. Domain of $\hat{\beta}$ Under the McCormick LP Relaxation (Algorithm 1 and Appendix J)

- **Compiled source location (`arXiv:2608.03737v1`)**:
  - Algorithm 1 lines 18–23 (`paper/algo_alpha_beta_delta.tex:38-52`, with $\beta$ computed on
    line 22),
  - Appendix J (`main.tex:680-693`, the McCormick LP relaxation for $\max(A - B)$).
- **Note**: Appendix J states that its McCormick LP relaxation gives the maximum of $A - B$ over
  all distributions within the uncertainty box, and Algorithm 1 line 22 substitutes its optimal
  value $\phi_{\mathrm{LP}}$ directly into the $\hat{\beta}$ logarithm formula of Definition 5.1.
  While $\phi_{\mathrm{LP}}$ is indeed a valid upper bound on the exact maximum $\hat{\phi}$
  (`uncertaintyPairPhi_le_of_mccormick_ub`), the relaxation gap can cause $\phi_{\mathrm{LP}}$ to
  exceed $1 - (1 - \hat{\delta}) e^{-\hat{\alpha}}$ (and even exceed $1$) even when
  $\hat{\delta}_{\mathrm{raw}} < 1$ and the coordinate boxes are clamped to $[0, 1]$. In this
  regime the denominator $1 + (-1 + \phi_{\mathrm{LP}}) e^{\hat{\alpha}} - \hat{\delta}$ becomes
  strictly positive while the numerator remains strictly negative, making the argument of $\ln$ in
  $\hat{\beta}$ strictly negative.
- **Lean counterexample**: `Papers.arxiv_2608_03737.counterexample_mccormick_lp_neg_log_arg` in
  `Papers/arxiv_2608_03737/UncertaintyAlgorithms.lean` constructs the strictly positive Markov
  kernel $P_K = ((5/12, 5/12, 1/6), (1/6, 5/12, 5/12))$ on `Fin 2 → Fin 3 → ℝ` with
  $\Delta \equiv 2/5$, where $\hat{\delta}_{\mathrm{raw}} = 49/60 < 1$ and
  $\hat{\alpha} = \ln 49 > 0$, yet the probability-clamped McCormick LP admits a feasible solution
  $(Z, P_K(0), P_K(1))$ with objective $\sum_u Z_u = 907/820 > 1$ for which the numerator of
  $\hat{\beta}$ is strictly negative ($-5234/615 < 0$) and the denominator is strictly positive
  ($662/123 > 0$).
- **Formalized statement**: `optimalCPL_le_algorithm1_dependencyTriadCPL` in
  `Papers/arxiv_2608_03737/UncertaintyAlgorithms.lean` proves that any McCormick LP upper bound
  $\varphi_{\mathrm{LP}}$ satisfying $\hat{\delta}_{\mathrm{raw}} < 1$ and the explicit
  logarithm-domain condition
  $1 + (-1 + \varphi_{\mathrm{LP}}) e^{\hat{\alpha}} - \hat{\delta} < 0$ yields a well-defined
  $\beta_{\mathrm{LP}} = \mathrm{limitCalibratedBeta}(\hat{\alpha}, \hat{\delta}, \varphi_{\mathrm{LP}})$
  whose Dependency Triad CPL upper-bounds $\mathrm{CPL}^\star(P_A, \varepsilon)$ for all $P_A$
  within uncertainty $\Delta$ of $P_K$ and all $\varepsilon \ge 0$.

### 4. Componentwise-Maximum Supremum Domination for $\beta < 0$ (Corollary J.1)

- **Compiled source location (`arXiv:2608.03737v1`)**:
  - Appendix J, Corollary J.1 (`main.tex:654-660`).
- **Note**: Corollary J.1 states that for any two Dependency Budget characterizations
  $(\alpha_1, \beta_1, \delta_1)$ and $(\alpha_2, \beta_2, \delta_2)$, the componentwise maximum
  $(\overline{\alpha}, \overline{\beta}, \overline{\delta}) =
  (\max\{\alpha_1, \alpha_2\}, \max\{\beta_1, \beta_2\}, \max\{\delta_1, \delta_2\})$
  upper-bounds both characterizations, citing monotonicity of Corollary 4.6 in $\alpha$, $\beta$,
  and $\delta$. However, in the second branch ($e^\alpha - 1 - \delta(e^\varepsilon - 1) \ge 0$),
  the linear-fractional determinant governing monotonicity in $e^\alpha$ equals
  $$(e^\beta - 1)(1 - \delta)(e^\varepsilon - 1)\bigl((e^\beta - 1) +
    (e^\beta - 1 + \delta)(e^\varepsilon - 1)\bigr),$$
  which becomes strictly negative when $\beta < 0$ and
  $(e^\beta - 1) + (e^\beta - 1 + \delta)(e^\varepsilon - 1) > 0$. Strictly negative $\beta$
  arises on genuine well-posed Definition 5.1 Dependency Budgets (with $\hat{\delta}_{\mathrm{raw}}
  < 1$ whenever $\hat{\phi} < \hat{\delta}$, as well as in positive-budget Theorem 4.4
  calibrations), causing the componentwise maximum to produce a strictly smaller CPL estimate than
  one of the constituent budgets.
- **Lean counterexample**: `Papers.arxiv_2608_03737.counterexample_corJ1_neg_beta` in
  `Papers/arxiv_2608_03737/UncertaintyAlgorithms.lean` constructs two strictly positive discrete
  Markov kernels $P_1, P_2$ on `Fin 2 → Fin 3 → ℝ` with distinct conditional rows and strictly
  positive uncertainties $\Delta_1, \Delta_2$ satisfying $\hat{\delta}_{\mathrm{raw}} = 4/5 < 1$,
  whose Definition 5.1 Dependency Budgets are
  $(\hat{\alpha}_1, \hat{\beta}_1, \hat{\delta}_1) = (\ln 3, \ln(3/5), 4/5)$ and
  $(\hat{\alpha}_2, \hat{\beta}_2, \hat{\delta}_2) = (\ln 9, \ln(43/131), 4/5)$ (with
  $\hat{\beta}_2 < \hat{\beta}_1 < 0$), and proves that at $\varepsilon = \ln 3$ the componentwise
  maximum $(\ln 9, \ln(3/5), 4/5)$ gives
  $\mathrm{dependencyTriadCPL} = \ln(125/53) < \ln(5/2) =
  \mathrm{dependencyTriadCPL}(\hat{\alpha}_1, \hat{\beta}_1, \hat{\delta}_1, \ln 3)$.
- **Formalized statement**:
  - `dependencyTriadCPL_sup_bounds` (together with `alphaGammaDeltaCPL_mono_alpha`,
    `alphaGammaDeltaCPL_mono_delta`, and `dependencyTriadCPL_mono_beta`) in
    `Papers/arxiv_2608_03737/DependencyTriad.lean` proves Corollary J.1 under the sharp
    nonnegativity condition $\beta_1, \beta_2 \ge 0$, which holds automatically for every exact
    zero-uncertainty Dependency Triad (`limitCalibratedBeta_posExcess_nonneg`).
  - Theorem 4.8 (`optimalCPL_le_uncertainty_dependencyTriadCPL` in
    `Papers/arxiv_2608_03737/DistributionalUncertainty.lean`) remains valid even when
    $\hat{\beta} < 0$, because our proof establishes it directly via
    `pairwiseCPL_le_limit_dependencyTriadCPL` rather than through Corollary J.1.

## Source & Attribution

- **Title**: *Dependency Triad: A Metric to Quantify the Dependencies Between Attributes for Local Differential Privacy*
- **Author(s)**: Sandaru Jayawardana, Sennur Ulukus, Ming Ding, Kanchana Thilakarathna
- **Copyright**: Copyright © 2026 Sandaru Jayawardana, Sennur Ulukus, Ming Ding, Kanchana Thilakarathna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03737 (`arXiv:2608.03737v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems,
corollaries, and algorithmic/statistical formulations in Sections 2–5 and Appendices A–K of
`arXiv:2608.03737v1` under standard Lean axioms. All declarations live inside
`namespace Papers.arxiv_2608_03737` and are stated on canonical discrete probability and
differential-privacy carriers (`ProbabilityTheory.IsProbDist`,
`InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.IsPureLocalDP`,
`InformationTheory.IsPureDP`).

The empirical evaluations, dataset experiments, runtime/space measurements, and neural
attribute-inference attack benchmarks in Section 6 and Appendices L–N are experimental rather
than mathematical theorems and are not formalized.

Four statement discrepancies identified in Section 4.3, Section 5.1, Algorithm 1, and Appendix J
(including Corollary J.1) of `arXiv:2608.03737v1` are documented—each with a compiling Lean
counterexample on strictly positive discrete Markov kernels and a sharp amended theorem—in
`## Formalization Notes`.

## Module Overview

| Module | Paper Sections & Results | Headline Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2608_03737/Preliminaries.lean) | Sec. 2.1–2.2 (Definition 2.1, Eqs. (2)–(6), Corollary 2.2), Sec. 4.2.2 shared sparsity definitions, App. B (Lemma B.1) | `linearFractionalFn_le_of_det_nonneg`, `IsLocalDP`, `isLocalDP_iff_isPureDP`, `mechanismCPL_le_optimalCPL`, `exists_isLocalDP_mechanismCPL_eq_optimalCPL`, `tendsto_pairwiseCPL_atTop`, `tendsto_optimalCPL_atTop`, `alphaGammaDeltaCPL`, `alphaGammaDeltaCPL_eq_altRep` |
| [`RatioApproximation.lean`](Papers/arxiv_2608_03737/RatioApproximation.lean) | Sec. 4.2.1 (Theorem 4.1, Corollary 4.2), App. C (Proposition C.1, Corollary C.2), App. D | `cplObjective_le_alphaGammaObjBound`, `pairwiseCPL_eq_alphaGammaCPL_of_boundary`, `pairwiseCPL_eq_alphaGammaCPL_of_card_two`, `sSup_pairwiseCPL_eq_sSup_boundary_eq_alphaGammaCPL`, `alphaGammaCPL_ge_swap_iff` |
| [`SparseCharacterization.lean`](Papers/arxiv_2608_03737/SparseCharacterization.lean) | Sec. 4.2.2 (Theorem 4.3), App. E (Corollary E.1), App. A (Algorithm 3, HCC) | `fixedSubsetUpperFn_le_fixedSubsetOptVal`, `fixedSubsetOptVal_mono_deltas`, `pairwiseCPL_le_alphaGammaDeltaCPL`, `pairwiseCPL_le_sparse_alphaGammaDeltaCPL`, `exists_probDist_eq_alphaGammaDeltaCPL`, `cplObjective_thresholdSubset_eq_maxCplObjective` |
| [`CalibrationAndTriad.lean`](Papers/arxiv_2608_03737/CalibrationAndTriad.lean) | Sec. 4.2.4 (Theorem 4.4), App. F (Proposition F.1, Lemma F.2, Proposition F.3) | `calibratedBeta`, `calibratedGPrime`, `optGPrime_calibratedBeta_eq_calibratedGPrime`, `calibratedAltObj_mono_of_nonneg`, `calibratedGPrime_ge_of_le`, `alphaGammaDeltaCPL_calibratedBeta_pairwiseCPL_at_eps0`, `alphaGammaDeltaCPL_calibratedBeta_optimalCPL_at_eps0`, `pairwiseCPL_le_calibrated_alphaGammaDeltaCPL`, `optimalCPL_le_calibrated_alphaGammaDeltaCPL` |
| [`DependencyTriad.lean`](Papers/arxiv_2608_03737/DependencyTriad.lean) | Sec. 4.2.4 (Corollary 4.5, Corollary 4.6, Corollary 4.7), Algorithm 2, App. G, App. H, App. I, App. J (Corollary J.1) | `limitCalibratedBeta`, `limitCalibratedBeta_posExcess_nonneg`, `tendsto_calibratedBeta_nhdsWithin_zero`, `limitCalibratedBeta_posExcess_le_sparseGammaParam`, `dependencyTriadCPL`, `pairwiseCPL_le_limit_dependencyTriadCPL`, `dependencyTriadCPL_mono_beta`, `dependencyTriadCPL_sup_bounds` |
| [`DistributionalUncertainty.lean`](Papers/arxiv_2608_03737/DistributionalUncertainty.lean) | Sec. 2.3, Sec. 3.1 (bilinear-fractional CPL optimization), Sec. 4.3 (Theorem 4.8), Sec. 5.1 (Definition 5.1), App. J | `uncertaintyAlpha`, `uncertaintyDelta`, `uncertaintyPhi`, `uncertaintyBeta`, `uncertaintyPhi_eq_sSup`, `uncertainty_limitCalibratedBeta_denom_neg`, `optimalCPL_le_uncertainty_dependencyTriadCPL`, `cplObjective_le_exp_uncertainty_dependencyTriadCPL`, `optimalCPL_le_eps_of_uncertaintyDelta_eq_one`, `uncertaintyAlpha_zero` |
| [`UncertaintyAlgorithms.lean`](Papers/arxiv_2608_03737/UncertaintyAlgorithms.lean) | Sec. 5.2 & App. J (Algorithm 1, McCormick LP relaxation), Sec. 5.4 (range and standard-deviation uncertainty estimators), App. K (calibration loss), and `## Formalization Notes` counterexamples | `max_zero_sub_le_mccormickEnvelope`, `uncertaintyPairPhi_le_of_mccormick_ub`, `optimalCPL_le_algorithm1_dependencyTriadCPL`, `exists_nondegenerate_algorithm1_witness`, `isMatrixWithinUncertainty_rangeUncertainty`, `isMatrixWithinUncertainty_mean_rangeUncertainty`, `splBudget_isCalibrationFeasible`, `counterexample_corJ1_neg_beta` |

## Importing the Modules

Import concrete leaf modules directly (no umbrella module is used):

```lean
import Papers.arxiv_2608_03737.RatioApproximation
import Papers.arxiv_2608_03737.SparseCharacterization
import Papers.arxiv_2608_03737.UncertaintyAlgorithms
```
