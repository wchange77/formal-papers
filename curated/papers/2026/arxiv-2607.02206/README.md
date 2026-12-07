# Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction (`arXiv:2607.02206v1`)

## Source & Attribution

- **Title**: *Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction*
- **Author(s)**: Yurui Zheng, Ying Jin
- **Copyright**: Copyright © 2026 Yurui Zheng, Ying Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02206 (`arXiv:2607.02206v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical definitions, equivalences, duality theory, randomized-seed reductions, finite-sample conformal calibration guarantees, analytical experiment verifications, and boundary counterexamples of `arXiv:2607.02206v1` in Lean 4 inside `namespace Papers.arxiv_2607_02206` (concrete modules under `Papers/arxiv_2607_02206/`).

- **Section 4 / Appendix B.9 formalization notes**: As detailed in [Formalization Notes](#formalization-notes), the finite-sample policy-coupled coverage guarantee for two-step `PC-RACP` (Theorem 4.2, `04_cpset.tex:131-137`) incorporates two explicit boundary and tie-breaking conventions, together with explicit training-fold conditioning (`Z_train`, `κ_hat`) and the nonempty learning-fold guard `0 < n_learn`:
  1. Calibrated multipliers $\beta^*, \beta^{\mathrm{full}}(y) \in [0, \infty]$ (`ℝ≥0∞`) return the full outcome space $\mathcal{Y}$ (`Set.univ`) at $+\infty$ (`⊤`) when finite-$\beta$ empirical score coverage is unattainable; necessity is proved in `Papers.arxiv_2607_02206.counterexample_pcRacp_finite_beta_no_fallback`.
  2. Set-induced action ties between Step 2 ($\hat{\beta}$) and Step 3 ($\beta^* < \infty$) are resolved either via preferred-action tie-breaking `piRAPref` (`Papers.arxiv_2607_02206.pcRacp_full_and_split_coverage_piRAPref`, `Papers.arxiv_2607_02206.pcRacp_algorithm1_threeSplit_coverage`) or via almost-sure strict dominance at finite calibrated multipliers under canonical `piRA` (`Papers.arxiv_2607_02206.pcRacp_full_and_split_coverage_piRA`, `Papers.arxiv_2607_02206.pcRacp_algorithm1_threeSplit_coverage_piRA`), with necessity proved in `Papers.arxiv_2607_02206.counterexample_pcRacp_tie_breaking_mismatch` and joint non-vacuity proved in `Papers.arxiv_2607_02206.exists_pcRacp_standing_hypotheses_nonvacuous`.
- **Empirical experiments (Sections 5–6 & Appendix C)**: All analytical statements in the experiment sections—the Hillstrom worst-case utility table in Section 6.3, Eq. (6.1) (`05_simu.tex:174-182`), the plug-in baseline identities in Appendix C.2 (`06_appendix.tex:1198-1229`), and the randomized-trial coverage identification identity in Appendix C.3 (`06_appendix.tex:1231-1246`)—are formally proved. Purely numerical Monte Carlo simulation plots, dataset preprocessing summaries, and neural-network architecture/hyperparameter tables (`05_simu.tex` empirical figures/tables and Appendices C.1, C.4, C.5) carry no mathematical theorem statements.

---

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Setup.lean` | Bounded utilities, `infUtility`, canonical `finiteArgmax`, deterministic and randomized set-induced max–min policies and values (`piRA`, `nuRA`, `piRARand`, `nuRARand`), utility certificates (`IsUtilityCertificate`), expected certificate objective (`riskObjective`), per-action/policy-coupled coverage predicates, and PCC ambiguity class (`pccAmbiguitySet`). |
| `DecisionOptimality.lean` | Certificate validity of `nuRA`, saddle-point max–min decision optimality of `piRA` over `pccAmbiguitySet` (Theorem 2.1), and Hillstrom utility table verification. |
| `UpperQuantile.lean` | Extended-real and real upper quantiles (`upperQuantileEReal`, `upperQuantileVal`), right-continuity on $[0, 1)$ (Property 1), threshold infimum identity, and conditional quantiles `gamma`, `theta`, `optAction`. |
| `ProblemEquivalences.lean` | Exact value and optimal-solution equivalences among `RA-DPO`, `RA-CPO-1`, and `RA-CPO-2` (Theorems 3.1 & 3.2) and their randomized counterparts `RA-DPO-Rand`, `RA-CPO-1-Rand`, and `RA-CPO-2-Rand` (Theorems A.3 & A.4). |
| `ThresholdReformulation.lean` | Conditional threshold set optimality (Propositions 3.3 & A.5) and one-dimensional coverage-allocation reductions `RA-CPO-2 ↔ RA-CPO-2'` and `RA-CPO-2-Rand ↔ RA-CPO-2'-Rand`. |
| `LagrangianDuality.lean` | Pointwise Lagrangian supremum `mBeta`, maximizer set `maximizerSet`, extreme maximizers `tLow` and `tHigh`, Topkis monotonicity, right-continuity, directional derivatives, and Borel measurability. |
| `RandomizationReduction.lean` | Conditional simulation from an independent uniform seed (Lemma B.1), equivalence of two-seed and single-seed randomized `RA-DPO` (Theorem A.1), and deterministic policy attainment for fixed prediction sets (Proposition A.2). |
| `OptimalPredictionSets.lean` | Expected dual objective `dualObjective`, weak and strong Lagrangian duality, explicit optimal randomized endpoint-mixture rules (Theorem A.6), and explicit deterministic optimal prediction sets under almost-sure maximizer uniqueness (Theorem 3.4). |
| `CalibrationAlgorithm.lean` | Outcome-model lifting (`liftActionOutcomeKernel`), training-fold specialization (`condTrainKernel`), Step 2 policy learning (`learnedBeta`, `learnedPolicy`), extended-real calibrated thresholds (`pcRacpBetaStar`, `pcRacpBetaFull`, `pcRacpBetaFullMax`), prediction sets `pcRacpSet` and `pcRacpFullSet` (`mem_pcRacpFullSet_aHat_iff_of_ne_top`), nesting, and tie-breaking (`piRAPref` vs `piRA`). |
| `ConformalCalibration.lean` | Observational law `loggedObsLaw`, Bayes propensity covariate-shift identity, finite-sample policy-coupled coverage guarantees (`pcRacp_algorithm1_threeSplit_coverage`, `pcRacp_algorithm1_threeSplit_coverage_piRA`, `pcRacp_algorithm1_fixedModel_coverage`), plug-in baseline (Appendix C.2), and randomized-trial coverage identification (Appendix C.3). |
| `FallbackCounterexample.lean` | Finite-real-multiplier counterexample (`counterexample_pcRacp_finite_beta_no_fallback`) and Section 4 standing-hypothesis non-vacuity witness (`exists_pcRacp_standing_hypotheses_nonvacuous`). |
| `Counterexamples.lean` | Step 2 vs Step 3 tie-breaking mismatch counterexample (`counterexample_pcRacp_tie_breaking_mismatch`) and re-export of `FallbackCounterexample`. |

---

## Theorem-by-Theorem Source Correspondence

| Paper Reference (`arXiv:2607.02206v1`) | Lean Declarations (`Papers.arxiv_2607_02206.*`) | Module |
|:--- |:--- |:--- |
| Eq. (2.1) (`02_prelim.tex:25`) | `IsUtilityCertificate` | `Setup.lean` |
| Eq. (2.2) (`02_prelim.tex:33`) | `riskObjective` | `Setup.lean` |
| Eq. (2.3) (`02_prelim.tex:56`) | `infUtility`, `nuRA`, `piRA`, `infUtility_piRA_eq_nuRA` | `Setup.lean` |
| Eqs. (2.4)–(2.6) (`02_prelim.tex:81-95`) | `HasPerActionCoverage`, `HasPolicyCoverage`, `HasUniversalPolicyCoverage`, `pccAmbiguitySet` | `Setup.lean` |
| Eq. (2.7) (`02_prelim.tex:116`) | `nuRA_isUtilityCertificate`, `integral_nuRA_le_riskObjective` | `DecisionOptimality.lean` |
| **Theorem 2.1** (`02_prelim.tex:125`, App. B.1) | `saddleValue_le_riskObjective_piRA`, `inf_riskObjective_le_saddleValue`, `riskObjective_piRA_eq_saddleValue`, `piRA_worstCase_optimal`, `piRA_worstCase_optimal_canonical` | `DecisionOptimality.lean` |
| `RA-DPO`, `RA-CPO-1`, `RA-CPO-2` definitions (`03_optimality.tex:16-47`) | `IsFeasibleRADPO`, `IsFeasibleRACPO1`, `IsFeasibleRACPO2`, `optRADPO`, `optRACPO1`, `optRACPO2`, `IsOptimalRADPO`, `IsOptimalRACPO1`, `IsOptimalRACPO2` | `ProblemEquivalences.lean` |
| **Theorem 3.1** (`03_optimality.tex:50`, App. B.2) | `optRADPO_eq_optRACPO1`, `exists_optimalRACPO1_of_optimalRADPO`, `optimalRADPO_of_optimalRACPO1` | `ProblemEquivalences.lean` |
| **Theorem 3.2** (`03_optimality.tex:58`, App. B.3) | `optRACPO1_eq_optRACPO2`, `exists_optimalRACPO2_of_optimalRACPO1`, `optimalRACPO1_of_optimalRACPO2`, `optRADPO_eq_optRACPO2`, `optimalRADPO_of_optimalRACPO2` | `ProblemEquivalences.lean` |
| Upper quantile definition (`03_optimality.tex:84`) | `upperQuantileEReal`, `upperQuantileVal`, `quantile_le_upperQuantileVal` | `UpperQuantile.lean` |
| **Property 1** (`06_appendix.tex:411`, App. B.4) | `tendsto_upperQuantileEReal_nhdsGT`, `continuousWithinAt_Ici_upperQuantileEReal`, `continuousWithinAt_Ioi_upperQuantileVal` | `UpperQuantile.lean` |
| Conditional quantiles (`03_optimality.tex:90-92`) | `condUtilDist`, `gamma`, `theta`, `optAction` | `UpperQuantile.lean` |
| **Proposition 3.3** (`03_optimality.tex:99`, App. B.5) | `optimalThresholdSet`, `condCoverage_optimalThresholdSet`, `nuRA_le_theta_of_condCoverage`, `nuRA_optimalThresholdSet` | `ThresholdReformulation.lean` |
| Reformulation `RA-CPO-2 ↔ RA-CPO-2'` (`03_optimality.tex:110-132`) | `inducedCoverageRule`, `raCPO2_to_raCPO2'`, `raCPO2'_to_raCPO2`, `raCPO2_sup_eq_raCPO2'`, `optimalThresholdSet_isOptimal_raCPO2` | `ThresholdReformulation.lean` |
| Optimal coverage allocation $g(x, \beta)$ (`03_optimality.tex:137`) | `gOpt`, `gOptUI`, `gOptUI_coe` | `OptimalPredictionSets.lean` |
| **Theorem 3.4** (`03_optimality.tex:145`, App. B.6) | `exists_deterministic_optimal_raCPO2'`, `exists_deterministic_optimal_raCPO` | `OptimalPredictionSets.lean` |
| Section 4 Steps 1–2 & Eq. (4.1) (`04_cpset.tex:30-70`) | `liftActionOutcomeKernel`, `condTrainKernel`, `gamma_liftActionOutcomeKernel`, `empiricalMeanCoverage`, `learnedBeta`, `learnedBeta_attains`, `learnedCoverage`, `learnedPolicy` | `CalibrationAlgorithm.lean` |
| Section 4 Step 3, Eqs. (4.2)–(4.3), **Remark 4.1**, Eqs. (4.4)–(4.5) (`04_cpset.tex:74-126`) | `pcRacpSel`, `calibScore`, `pcRacpRel`, `propensityWeight`, `pcRacpBetaStar`, `pcRacpBetaFull`, `pcRacpBetaFullMax`, `pcRacpSet`, `pcRacpFullSet`, `mem_pcRacpFullSet_aHat_iff_of_ne_top`, `pcRacpFullSet_subset_pcRacpSet` | `CalibrationAlgorithm.lean` |
| **Theorem 4.2 / Algorithm 1** (`04_cpset.tex:131-163`, App. B.9) | `loggedObsLaw`, `loggedObsLaw_restrict_withDensity_eq`, `pcRacp_full_and_split_coverage_aHat`, `pcRacp_full_and_split_coverage_piRAPref`, `pcRacp_full_and_split_coverage_piRA`, `pcRacp_algorithm1_threeSplit_coverage`, `pcRacp_algorithm1_threeSplit_coverage_piRA`, `pcRacp_algorithm1_fixedModel_coverage` (repaired; see [Formalization Notes](#formalization-notes)), `counterexample_pcRacp_finite_beta_no_fallback`, `counterexample_pcRacp_tie_breaking_mismatch`, `exists_pcRacp_standing_hypotheses_nonvacuous` | `ConformalCalibration.lean`, `FallbackCounterexample.lean`, `Counterexamples.lean` |
| Section 6.3, Eq. (6.1) (`05_simu.tex:174-182`) | `hillstromUtility`, `hillstrom_infUtility_table`, `exists_hillstrom_pccAmbiguitySet_nonvacuous` | `DecisionOptimality.lean` |
| **Lemma B.1** (`06_appendix.tex:855`, App. B.7) | `universal_simulation` | `RandomizationReduction.lean` |
| **Theorem A.1** (`06_appendix.tex:38`, App. B.7) | `IsFeasibleRADPOTwoSeed`, `optRADPOTwoSeed_eq_optRADPORand`, `exists_optimalRADPORand_of_optimalRADPOTwoSeed`, `optimalRADPOTwoSeed_of_optimalRADPORand` | `RandomizationReduction.lean` |
| **Proposition A.2** (`06_appendix.tex:50`, App. B.8) | `exists_levelSetInvariant_feasibleRADPORand`, `exists_levelSetInvariant_optimalRADPORand` | `RandomizationReduction.lean` |
| **Theorems A.3 & A.4** (`06_appendix.tex:87-105`, App. B.3 & App. B.2) | `optRACPO1Rand_eq_optRACPO2Rand`, `exists_optimalRACPO2Rand_of_optimalRACPO1Rand`, `optimalRACPO1Rand_of_optimalRACPO2Rand`, `optRADPORand_eq_optRACPO1Rand`, `exists_optimalRACPO1Rand_of_optimalRADPORand`, `optimalRADPORand_of_optimalRACPO1Rand`, `optRADPORand_eq_optRACPO2Rand`, `optimalRADPORand_of_optimalRACPO2Rand` | `ProblemEquivalences.lean` |
| **Proposition A.5** (`06_appendix.tex:124`, App. B.5) & `RA-CPO-2-Rand ↔ RA-CPO-2'-Rand` | `nuRARand_le_theta_of_condCoverage`, `nuRARand_optimalThresholdSet`, `raCPO2Rand_to_raCPO2'Rand`, `raCPO2'Rand_to_raCPO2Rand`, `raCPO2Rand_sup_eq_raCPO2'Rand`, `optimalThresholdSet_isOptimal_raCPO2Rand` | `ThresholdReformulation.lean` |
| **Theorem A.6** (`06_appendix.tex:165`, App. B.6) | `mBeta`, `maximizerSet`, `tLow`, `tHigh`, `dualExpectation`, `dualObjective`, `weak_duality_raCPO2'Rand`, `exists_dual_minimizer`, `one_sub_alpha_mem_Icc_at_dual_minimizer`, `seedMixtureRule`, `exists_seedMixture_optimal_raCPO2'Rand`, `exists_seedMixture_optimal_raCPO_rand` | `LagrangianDuality.lean`, `OptimalPredictionSets.lean` |
| Appendix C.2 Plug-in Baseline (`06_appendix.tex:1198-1229`) | `pluginPredSet`, `pluginAction`, `pluginTheta`, `piRA_pluginPredSet_eq_pluginAction`, `nuRA_pluginPredSet_eq_pluginTheta` | `ConformalCalibration.lean` |
| Appendix C.3 Randomized-Trial Evaluation (`06_appendix.tex:1231-1246`) | `randomized_trial_coverage_identification`, `randomized_trial_binary_coverage_identification` | `ConformalCalibration.lean` |

---

## Formalization Notes

### Overview

All results in Sections 2 and 3 and Appendices A, B.1–B.8, C.2, and C.3 of `arXiv:2607.02206v1` formalize directly as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In Section 4 (`04_cpset.tex`) and its proof in Appendix B.9 (`06_appendix.tex:1007-1141`), making the finite-sample policy-coupled coverage guarantee (Theorem 4.2) completely rigorous requires two standard boundary and tie-breaking conventions, together with explicit training-fold conditioning (`Z_train`, `κ_hat`), the nonempty learning-fold guard `0 < n_learn`, and two minor typographical clarifications in the appendix prose.

---

### 1. Extended-Real $\beta = +\infty \implies \mathcal{Y}$ Fallback in Conformal Calibration

- **Source locations**: Eq. (4.2) (`04_cpset.tex:91-98`), Eq. (4.3) (`04_cpset.tex:100-103`), Remark 4.1 Eqs. (4.4)–(4.5) (`04_cpset.tex:111-126`), Theorem 4.2 (`04_cpset.tex:131-137`), and Appendix B.9 Step 2 (`06_appendix.tex:1079-1097`).
- **Note**:
  Equations (4.2) and (4.5) write the calibrated multiplier infima over real numbers $\beta \ge 0$, and Step 2 of Appendix B.9 (`06_appendix.tex:1079-1085`) uses the equivalence
  $$\frac{\sum_{i=1}^{n+1} w_i \mathbf{1}\{S_i(\beta^{\mathrm{full}}(Y_{n+1})) \ge 0\}}{\sum_{i=1}^{n+1} w_i} \ge 1 - \alpha \iff \mathrm{Quantile}\!\left(1 - \alpha; \sum_{i=1}^{n+1} p_i \delta_{V_i}\right) = 0.$$
  However, as $\beta \to +\infty$, $\hat{g}(x, \beta) \in [0, 1]$ and $\hat{\theta}(x, \hat{g}(x, \beta)) \ge \hat{\theta}(x, 1)$ remain bounded below by $\hat{\theta}(x, 1)$. Consequently, the finite-real feasible set over $\beta \in [0, \infty)$ can be empty for two distinct reasons:
  1. **Model support mismatch**: If the fitted outcome model $\widehat{P}(\cdot \mid X = x, A = a)$ from Step 1 overestimates the lower endpoint of $u(\hat{a}(x), Y(\hat{a}(x)))$ so that $\hat{\theta}(x, 1) > \inf_{y \in \mathcal{Y}} u(\hat{a}(x), y)$, then outcomes $y$ with $u(\hat{a}(x), y) < \hat{\theta}(x, 1)$ satisfy $S(z, \beta) < 0$ for every finite $\beta \ge 0$ and can never enter the literal finite-$\beta$ sets in Eqs. (4.3) or (4.4) for **any** real-valued choice of $\beta^*$ or $\beta^{\mathrm{full}}(y)$.
  2. **Finite-sample active weight budget**: Even under a well-specified model, the split ratio $\sum_{i \in \mathcal{I}_{\mathrm{calib}}^0} w_i / (\sum_{i \in \mathcal{I}_{\mathrm{calib}}^0} w_i + w_{\mathrm{test}})$ is strictly less than $1 - \alpha$ with positive finite-sample probability whenever $\mathcal{I}_{\mathrm{calib}}^0 = \{i \in \mathcal{I}_{\mathrm{calib}} : A_i = \hat{a}(X_i)\}$ is small or empty (paralleling the $+\infty$ quantile convention in Tibshirani et al., 2019, Theorem 2, cited at `06_appendix.tex:1096-1099`).
- **Formal counterexample**:
  `Papers.arxiv_2607_02206.counterexample_pcRacp_finite_beta_no_fallback` (in `Papers/arxiv_2607_02206/FallbackCounterexample.lean`) constructs an instance on $\mathcal{X} = \mathrm{Unit}$, $\mathcal{A} = \mathrm{Fin}\,2$, $\mathcal{Y} = [0, 1]$ satisfying every standing and local assumption of Section 4 (strict concavity and unique Lagrangian maximizers under both the true conditional law and the fitted Markov model, bounded measurable utilities, strictly positive known propensities, and strict action dominance) such that for every learning fold size $n_{\mathrm{learn}} \ge 1$, every calibration fold size $m \in \mathbb{N}$, and **every** real-valued multiplier rule $\beta^* : \Omega \to \mathbb{R}$ (and every real-valued family $\beta^{\mathrm{full}} : \Omega \to \mathcal{Y} \to \mathbb{R}$, $\beta_0^{\mathrm{full}} : \Omega \to \mathbb{R}$), the literal finite-real formulas `literalSplitSet` and `literalFullSet` achieve marginal policy-coupled coverage $\le 1/2 < 3/4 = 1 - \alpha$ under both `piRA` and `piRAPref`.
- **Formalization convention / repair**:
  In `Papers/arxiv_2607_02206/CalibrationAlgorithm.lean`, `pcRacpBetaStar`, `pcRacpBetaFull`, and `pcRacpBetaFullMax` take values in the extended nonnegative reals $[0, \infty]$ (`ℝ≥0∞`), `pcRacpRel` holds at `⊤` (`pcRacpRel_top`), `pcRacpSet` returns `Set.univ` for all actions when $\beta^* = \top$ (`pcRacpSet_of_top`), and `pcRacpFullSet` includes $y$ at $a = \hat{a}(x)$ when $\beta^{\mathrm{full}}(y) = \top$ (matching Eq. (4.4) whenever finite by `mem_pcRacpFullSet_aHat_iff_of_ne_top`) and returns `Set.univ` at $a \ne \hat{a}(x)$ when $\beta_0^{\mathrm{full}} = \top$ (`pcRacpFullSet_of_ne_of_top`).

---

### 2. Action Tie-Breaking Between Step 2 ($\hat{\beta}$) and Step 3 ($\beta^* < \infty$)

- **Source locations**: Eq. (2.3) (`02_prelim.tex:56-62`), `04_cpset.tex:104`, `04_cpset.tex:125`, Theorem 4.2 (`04_cpset.tex:131-137`), and Appendix B.9 Steps 1 & 3 (`06_appendix.tex:1029-1036`, `06_appendix.tex:1105-1112`).
- **Note**:
  Steps 1 and 3 of Appendix B.9 prove the weak worst-case utility inequality
  $$\inf_{y \in \hat{C}(X_{\mathrm{test}}, \hat{a}(X_{\mathrm{test}}))} u(\hat{a}(X_{\mathrm{test}}), y) \ge \hat{\theta}(X_{\mathrm{test}}, \hat{g}(X_{\mathrm{test}}, \beta^*)) \ge \hat{\gamma}(X_{\mathrm{test}}, \hat{g}(X_{\mathrm{test}}, \beta^*), a) = \inf_{y \in \hat{C}(X_{\mathrm{test}}, a)} u(a, y)$$
  for all $a \ne \hat{a}(X_{\mathrm{test}})$ (and analogously for $\hat{C}^{\mathrm{full}}$ via $\beta_0^{\mathrm{full}}$), and deduce $\pi_{\mathrm{RA}}(X_{\mathrm{test}}; \hat{C}) = \hat{a}(X_{\mathrm{test}})$. Because $\pi_{\mathrm{RA}}(x; C) = \arg\max_{a \in \mathcal{A}} \inf_{y \in C(x, a)} u(a, y)$ is defined as a deterministic function of the sets $C$ alone, even when $s \mapsto \theta(x, s) + \beta s$ has a unique maximizer for all $x$ and all $\beta \ge 0$ and $\hat{a}(x)$ is the strictly unique maximizer at the Step 2 coverage level $\hat{g}(x, \hat{\beta})$, recalibrating $\beta^*$ on $\mathcal{I}_{\mathrm{calib}}$ in Step 3 shifts the coverage level to $\hat{g}(x, \beta^*) \ne \hat{g}(x, \hat{\beta})$, where a second action $a \ne \hat{a}(x)$ can attain equality $\hat{\gamma}(x, \hat{g}(x, \beta^*), a) = \hat{\theta}(x, \hat{g}(x, \beta^*))$ and win a fixed set-only tie-breaker. Since $\mathcal{I}_{\mathrm{calib}}^0$ only calibrates outcomes under $\hat{a}$, switching to an uncalibrated tied action $a \ne \hat{a}(X_{\mathrm{test}})$ can violate $1 - \alpha$ coverage.
- **Formal counterexample**:
  `Papers.arxiv_2607_02206.counterexample_pcRacp_tie_breaking_mismatch` (in `Papers/arxiv_2607_02206/Counterexamples.lean`) exhibits an instance ($n_{\mathrm{learn}} = 1$, $m = 3$, $\alpha = 1/4$) satisfying all Section 4 standing hypotheses—including unique Lagrangian maximizers for all $x$ and all $\beta \ge 0$ under both the true and fitted models and a strictly unique Step 2 maximizer $\hat{a}(x)$—on which $\beta^* < \infty$ holds with probability $343/512$, yet canonical `piRA` on both `pcRacpFullSet` and `pcRacpSet` has marginal coverage $\le 169/512 < 3/4 = 1 - \alpha$.
- **Formalization convention / repair**:
  We formalize both natural ways to resolve worst-case utility ties in `CalibrationAlgorithm.lean` and `ConformalCalibration.lean`:
  1. **Preferred-action tie-breaking (`piRAPref`)**: Since Algorithm 1 (`04_cpset.tex:161`) explicitly outputs both the learned policy $\hat{a}(\cdot)$ and the calibrated prediction sets, `piRAPref u u_max aHat C x` selects `aHat x` whenever `aHat x` attains $\nu_{\mathrm{RA}}(x; C)$ (`infUtility_piRAPref_eq_nuRA`), coinciding with `aHat x` at every finite threshold (`piRAPref_pcRacpSet_eq_aHat`, `piRAPref_pcRacpFullSet_eq_aHat`) and achieving unconditional finite-sample coverage $\ge 1 - \alpha$ (`pcRacp_full_and_split_coverage_piRAPref`, `pcRacp_algorithm1_threeSplit_coverage`).
  2. **Strict dominance at calibrated multipliers (`piRA`)**: Under almost-sure strict dominance $\hat{\gamma}(X_{\mathrm{test}}, \hat{g}(X_{\mathrm{test}}, \beta), a) < \hat{\theta}(X_{\mathrm{test}}, \hat{g}(X_{\mathrm{test}}, \beta))$ for $a \ne \hat{a}(X_{\mathrm{test}})$ at finite calibrated multipliers, canonical set-only `piRA` also coincides with $\hat{a}$ (`piRA_pcRacpSet_eq_aHat_of_strict`, `piRA_pcRacpFullSet_eq_aHat_of_strict`) and achieves finite-sample coverage $\ge 1 - \alpha$ (`pcRacp_full_and_split_coverage_piRA`, `pcRacp_algorithm1_threeSplit_coverage_piRA`), with joint non-vacuity verified in `exists_pcRacp_standing_hypotheses_nonvacuous`.

---

### 3. Training-Fold Conditioning and Explicit Domain Guards

- **Three-split training fold (`Z_train`, `κ_hat`) vs. Appendix B.9 conditioning**:
  Algorithm 1 (`04_cpset.tex:139-163`) fits the outcome model $\widehat{P}(\cdot \mid X, A)$ on a training fold $\mathcal{I}_{\mathrm{train}}$, whereas Appendix B.9 (`06_appendix.tex:1007-1141`) proves coverage conditionally on the independent training fold via a fixed fitted model. `pcRacp_algorithm1_threeSplit_coverage` and `pcRacp_algorithm1_threeSplit_coverage_piRA` formalize the full 3-split setup directly using a training fold `Z_train : Fin n_train → Ω → 𝒳 × 𝒜 × 𝒴` and training-dependent Markov outcome model `κ_hat : Kernel ((Fin n_train → 𝒳 × 𝒜 × 𝒴) × 𝒳) (𝒜 → 𝒴)` specialized via `condTrainKernel`, assuming joint independence `IndepFun (Z_train, X_learn) (Z_cal, (X_test, Y_test))` and mutual independence of `(Z_cal, X_test, Y_test)`; `pcRacp_algorithm1_fixedModel_coverage` records the fixed-`κ_hat` conditional corollary.
- **Nonempty policy-learning fold (`0 < n_learn`)**:
  Eq. (4.1) (`04_cpset.tex:62`) defines $\hat{\beta}$ via the empirical average $\frac{1}{|\mathcal{I}_{\mathrm{learn}}|} \sum_{i \in \mathcal{I}_{\mathrm{learn}}} \hat{g}(X_i, \beta) \ge 1 - \alpha$. Because Lean's real division totalizes `0 / 0 = 0`, `learnedBeta_attains`, `learnedBeta_le_iff`, `pcRacp_algorithm1_threeSplit_coverage`, `pcRacp_algorithm1_threeSplit_coverage_piRA`, and `pcRacp_algorithm1_fixedModel_coverage` state the implicit nonemptiness requirement `0 < n_learn` explicitly.
- **Bounded utility lower bound in Theorem 2.1 (`inf_riskObjective_le_saddleValue`)**:
  Section 2.1 (`02_prelim.tex:12`) assumes utilities $u : \mathcal{A} \times \mathcal{Y} \to \mathbb{R}$ are bounded (`∀ a y, u_min ≤ u a y` and `u a y ≤ u_max`); `inf_riskObjective_le_saddleValue` carries `{u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y)` explicitly alongside the sibling Theorem 2.1 statements.

---

### 4. Minor Typographical Notes in Appendix B.9

- **`06_appendix.tex:1079`**: Writes "By the definition of $\beta^{\mathrm{full}}(y)$ in Eq. (4.2)" where Eq. (4.5) is intended.
- **`06_appendix.tex:1129`**: Writes "the monotonicity (non-increasing) of $\hat{\gamma}(x, t, \beta)$ in the argument $t$" where the third argument is the action $a \in \mathcal{A}$ ($\hat{\gamma}(x, t, a)$), matching the displayed inequality on `06_appendix.tex:1136-1138`.
