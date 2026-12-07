# Formalization of `arXiv:2602.10018v1`

Lean 4 formalization of Mingyi Zheng and Ying Jin, *"Online Selective Conformal Prediction with
Asymmetric Rules: A Permutation Test Approach"* (`arXiv:2602.10018v1`).

All mathematical results are formalized inside `namespace Papers.arxiv_2602_10018` with zero
`sorry`s and proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Verification Summary

- **Compiled mathematical content**: All definitions, assumptions, lemmas, propositions, theorems,
  remarks, and algorithms from Sections 1–3 and Appendices A–B of `arXiv:2602.10018v1` are
  formalized, together with the four concrete covariate-dependent selection rules of Section 4.1
  and the equal and exponentially decaying weight families of Section 4.3. Sections 4–5 otherwise
  report empirical drug-discovery applications and simulation studies (plots and experimental
  tables), which contain no additional mathematical theorems.
- **Formalization notes**: Four local mathematical discrepancies in the compiled preprint (`arXiv:2602.10018v1`)
  are documented in [Formalization Notes](#formalization-notes), each accompanied by a formal counterexample under
  standard Lean axioms in `Counterexamples.lean` and a sharp formally verified repair in the
  corresponding module.
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); no external
  axioms or megatheorems are used.

## Module Map

| Module | Paper Section(s) | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2602_10018/Basic.lean` | §2, App. B.1 | `card_subset_self_rank_le`, `sum_subset_uniformMeasure_rand_eq`, `lemma_perm_exchangeable`, `conformalQuantile`, `le_conformalQuantile_div_iff` |
| `Papers/arxiv_2602_10018/FullOrbit.lean` | §2.2–2.3, App. B.1 | `selOrbitPValue`, `selOrbitRandPValue`, `cond_measureReal_selOrbitPValue_le`, `cond_measureReal_prod_selOrbitRandPValue_eq` |
| `Papers/arxiv_2602_10018/MonteCarlo.lean` | §2.2–2.3, App. B.1 | `selMCPValue`, `selMCRandPValue`, `cond_measureReal_prod_selMCPValue_le`, `cond_measureReal_prod_selMCRandPValue_eq` |
| `Papers/arxiv_2602_10018/PEMICore.lean` | §2.2 | `pemiPermute`, `pemiRefFull`, `pemiRefOpt`, `pemiDetSetFull`, `pemiRandSetFull`, `pemiDetSetMC`, `pemiRandSetMC` |
| `Papers/arxiv_2602_10018/GeneralPEMI.lean` | §1, §2.1–2.3, App. B.1 | `ExchangeableDataProcess` (Assump. 1), `permPredictionSet_coverage`, `fcpPredictionSet_coverage`, `pemiRefFull_eq_jomi_repaired` & `pemiDetSetFull_eq_jomi` (repaired Rem. 1), `pemi_perm_exchangeable` (Lem. 1), `thm_general_scc_full_det`, `thm_general_scc_full_rand`, `thm_general_scc_mc_det`, `thm_general_scc_mc_rand` (Thm. 1) |
| `Papers/arxiv_2602_10018/Extensions.lean` | §2.4–2.6, App. B.2–B.4 | `thm_offline_scc`, `thm_offline_scc_rand` (Thm. 2), `thm_taxonomy_scc`, `lemma_strong_scc` (Lem. 2), `thm_fcr` (Thm. 3), `thm_most_general_scc`, `thm_most_general_scc_of_joint_exchangeable` (Thm. 4) |
| `Papers/arxiv_2602_10018/CovariateAndConformal.lean` | §3.1–3.2, §4.1, App. A.1–A.2, B.5–B.7 | `prop_covariate` (Prop. 1 / Prop. 4(a)), `alg1_covariate_pemi_scc` (Alg. 1), `mem_pemiRandSetMC_covariate_iff` (repaired Prop. 4(b)), `decisionDrivenSel`, `weightedQuantileCovSel`, `weightedAverageCovSel`, `uncertaintyOptCovSel`, `weightedConformalPValue_valid_equal_weights`, `prop_pvalue_threshold` (Prop. 2), `prop_elond_threshold` (Prop. 5 / App. A.2), `alg2_conformal_pvalue_scc` & `alg2_conformal_elond_scc` (Alg. 2) |
| `Papers/arxiv_2602_10018/EarlierOutcomes.lean` | §3.3, §4.3, App. B.8 | `earlierOutcomeSel`, `earlierOutcomePValue_eq`, `prop_earlier_outcome_partition` (repaired Prop. 3), `alg3_earlier_outcomes_scc` (Alg. 3), `transformedOutcomeSel`, `residualOutcomeSel`, `mulOutcomeSel`, `equalWeights`, `expDecayWeights` |
| `Papers/arxiv_2602_10018/Counterexamples.lean` | `## Formalization Notes` | `rm_connection_jomi_literal_false`, `prop_covariate_full_b_literal_p_gt_one`, `prop_covariate_full_b_two_point_mismatch`, `prop_earlier_outcome_alpha_vs_beta_counterexample`, `prop_earlier_outcome_fix_last_counterexample`, `prop_earlier_outcome_nonstrict_ge_counterexample`, `weightedConformalPValue_invalid_general_weights`, `nonvacuity_pemi_main_theorems` |
| `Papers/arxiv_2602_10018.lean` | Umbrella | Re-exports all modules above |

## Statement Correspondence

| Paper Label | Source Location | Lean Declaration (`Papers.arxiv_2602_10018.*`) | Notes |
| --- | --- | --- | --- |
| Assumption 1 | `intro.tex:23–25` | `ExchangeableDataProcess` | Wraps `TauCeti.Probability.Exchangeable` |
| Warm-up (§2.1) | `method.tex:7–55` | `permPValue_eq_fcpPValue_of_symmetric`, `permPredictionSet_coverage`, `fcpPredictionSet_coverage` | Full conformal prediction as permutation test |
| Remark 1 (`rm:connection_jomi`) | `method.tex:127–130` | `pemiRefFull_eq_jomi_repaired`, `pemiDetSetFull_eq_jomi`, `rm_connection_jomi_literal_false` | Repaired `\pi(t) = i`; see `## Formalization Notes` §1 |
| Lemma 1 (`lemma: perm exchangeability`) | `appendix.tex:192–200` | `lemma_perm_exchangeable`, `pemi_perm_exchangeable` | Finite-group & `Equiv.Perm (Fin (n + 1))` versions |
| Theorem 1 (`thm: general scc`) | `method.tex:138–148` | `thm_general_scc_full_det`, `thm_general_scc_full_rand`, `thm_general_scc_mc_det`, `thm_general_scc_mc_rand` | Full-orbit and Monte Carlo, deterministic and randomized |
| Theorem 2 (`thm: offline scc`) | `method.tex:198–204` | `thm_offline_scc`, `thm_offline_scc_rand` | Incorporating `n_off` offline samples |
| Taxonomy (`eq:scc_taxonomy`) | `method.tex:213–243` | `thm_taxonomy_scc` | Conditional on arbitrary selection trajectory `A` |
| Lemma 2 (`eq: strong scc`) | `appendix.tex:378–383` | `lemma_strong_scc` | Strong selection-conditional coverage |
| Theorem 3 (`thm: fcr`) | `method.tex:244–246` | `thm_fcr_abstract`, `thm_fcr` | Finite-horizon FCR control |
| Theorem 4 (`thm: most general scc`) | `method.tex:286–292` | `thm_most_general_scc`, `thm_most_general_scc_of_joint_exchangeable` | Multiple test samples (`m` test points) |
| Proposition 1 / 4(a) (`prop: covariate`) | `instantiation.tex:29–42`, `appendix.tex:8–23` | `prop_covariate` | Deterministic covariate-dependent PEMI |
| Proposition 4(b) (`prop: covariate_full`) | `appendix.tex:24–41` | `mem_pemiRandSetMC_covariate_iff`, `not_mem_pemiRandSetMC_of_orderStatistic_lt`, `prop_covariate_full_b_literal_p_gt_one`, `prop_covariate_full_b_two_point_mismatch` | Repaired exact characterization; see `## Formalization Notes` §2 |
| Algorithm 1 (`alg: covariate dependent jomi online`) | `instantiation.tex:47–67` | `alg1CovariatePEMI`, `alg1_covariate_pemi_scc` | Covariate-dependent PEMI + SCC guarantee |
| Weighted conformal $p$-value | `instantiation.tex:81–85` | `weightedConformalPValue_valid_equal_weights`, `weightedConformalPValue_invalid_general_weights` | Equal-weight validity + general-weight counterexample; see `## Formalization Notes` §4 |
| Proposition 2 (`prop: pvalue threshold`) | `instantiation.tex:121–156` | `prop_pvalue_threshold` | Fixed and adaptive online $p$-value rules (LOND, SAFFRON, ADDIS) |
| Proposition 5 (`prop: elond threshold`) | `appendix.tex:55–104` | `prop_elond_threshold` | Offline + online e-LOND selection |
| Algorithm 2 (`alg: conformal p-value jomi online`) | `instantiation.tex:158–183` | `alg2ConformalPEMI`, `alg2_conformal_pvalue_scc`, `alg2_conformal_elond_scc` | Conformal $p$-value and e-LOND PEMI + SCC guarantees |
| Proposition 3 (`prop: earlier outcome partition`) | `instantiation.tex:241–268` | `prop_earlier_outcome_partition`, `prop_earlier_outcome_alpha_vs_beta_counterexample`, `prop_earlier_outcome_fix_last_counterexample`, `prop_earlier_outcome_nonstrict_ge_counterexample` | Repaired partition theorem; see `## Formalization Notes` §3 |
| Algorithm 3 (`alg: earlier outcomes jomi online`) | `instantiation.tex:271–292` | `alg3EarlierOutcomesPEMI`, `alg3_earlier_outcomes_scc` | Earlier-outcome PEMI + SCC guarantee |

## Formalization Notes

This document records differences from the source statements found in the compiled LaTeX source of
Mingyi Zheng and Ying Jin, *"Online Selective Conformal Prediction with Asymmetric Rules: A
Permutation Test Approach"* (`arXiv:2602.10018v1`). Each discrepancy is locally repairable; every
discrepancy is accompanied by a formal counterexample under standard Lean axioms in
`Papers/arxiv_2602_10018/Counterexamples.lean` and a formally verified adjusted formulation in the
corresponding module.

---

### 1. Remark 1 (`rm:connection_jomi`, `method.tex:129`): Permutation Index Orientation

- **Source statement (`method.tex:129`, `arXiv:2602.10018v1`)**: For a training-symmetric selection
  rule $\mathcal{S}$, Remark 1 states that the full-group PEMI reference set is
  $$\hat{R}_t(y) = \bigcup_{i \in \hat{R}_{\mathrm{JOMI}}(y) \cup \{t\}} \{\pi \in \Pi : \pi(i) = t\}.$$
  (The same sentence also writes $X_{n+1}$ in place of $X_t$ when defining $\hat{R}_{\mathrm{JOMI}}(y)$
  and $\hat{\mathcal{C}}_{\alpha,t}^{\mathrm{JOMI}}$.)
- **Note**: Because the permuted dataset (`eq:permuted_data_t`, `method.tex:66–67`) places
  datum $\pi(t)$ into the test position $t$, membership in $\hat{R}_t(y)$ depends on the value of
  $\pi(t)$ rather than $\pi^{-1}(t)$. For $t \ge 3$, a permutation $\pi$ with $\pi(i) = t$ for
  $i \in \hat{R}_{\mathrm{JOMI}}(y)$ need not satisfy $\pi(t) \in \hat{R}_{\mathrm{JOMI}}(y) \cup \{t\}$.
- **Formal counterexample**: `Papers.arxiv_2602_10018.rm_connection_jomi_literal_false`
  (`Counterexamples.lean`) constructs a training-symmetric rule on $t = 3$ selected data points
  and a 3-cycle $\pi$ satisfying $\pi(i) = t$ for $i \in \hat{R}_{\mathrm{JOMI}}(y)$ while
  $\pi \notin \hat{R}_t(y)$.
- **Formal repair**: Replacing $\pi(i) = t$ with $\pi(t) = i$ yields the exact fiber decomposition
  `Papers.arxiv_2602_10018.pemiRefFull_eq_jomi_repaired`, $p$-value identity
  `Papers.arxiv_2602_10018.pemiPValueFull_eq_jomi`, and prediction-set identity
  `Papers.arxiv_2602_10018.pemiDetSetFull_eq_jomi` (`GeneralPEMI.lean`).

---

### 2. Proposition 4(b) (`prop: covariate_full`, `appendix.tex:24–41, 578–641`): Randomized Covariate-Dependent PEMI Threshold

- **Source statement (`appendix.tex:24–41`, `arXiv:2602.10018v1`)**: Part (b) claims that the
  randomized PEMI prediction set $\widehat{\mathcal{C}}_{\alpha,t}^{\mathrm{rand}}(\Pi_t^{(M)})$
  equals $\{y \in \mathcal{Y} : v(X_t, y) \le q\}$, where $q$ is sampled from the two-point
  distribution on the $(r^*-1)$-th and $r^*$-th order statistics of $\{v(X_{\pi(t)}, Y_{\pi(t)})\}_{\pi \in B_t}$
  with probability
  $$p = \frac{\alpha |\widehat{R}_t| - (|B_t| - r^* + 1 - e_B^*)}{e_R^*}, \qquad e_R^* = \#\{\pi \in \widehat{R}_t : v(X_{\pi(t)}, Y_{\pi(t)}) = v_{(r^*)}\}.$$
- **Note**: There are two separate issues:
  1. The literal definition of $e_R^*$ evaluates the unknown true outcome $Y_t$ on permutations
     fixing $t$ (instead of counting $\pi \in \widehat{R}_t \setminus B_t$, which always tie with
     $v(X_t, y)$ regardless of $y$, plus $e_B^*$). When $v(X_t, Y_t) \ne v_{(r^*)}$, $e_R^*$ can be
     strictly smaller than the numerator, making $p > 1$.
  2. Even after replacing $e_R^*$ by the repaired count $e_R^{\mathrm{rep}} = (|\widehat{R}_t| - |B_t|) + e_B^*$,
     the proof step at `appendix.tex:608` ("if $v(X_t, y) < v_{(r^*)}$, then $p_t(y) > \alpha$ for
     all $U_t$") fails for intermediate candidate scores $v_{(r^*-1)} < v(X_t, y) < v_{(r^*)}$,
     where the $|\widehat{R}_t| - |B_t| \ge 1$ self-tying permutations still multiply $U_t$. Thus
     the randomized prediction set cannot in general be represented as $\{y : v(X_t, y) \le q\}$
     for that two-point threshold $q$, and the inclusion probability disagrees with $1 - p$.
- **Formal counterexamples**:
  - `Papers.arxiv_2602_10018.prop_covariate_full_b_literal_p_gt_one` (`Counterexamples.lean`)
    exhibits a concrete instance where literal $p = 11/5 > 1$.
  - `Papers.arxiv_2602_10018.prop_covariate_full_b_two_point_mismatch` (`Counterexamples.lean`)
    exhibits an instance with repaired $e_R^{\mathrm{rep}}$, $r^* = 2$, finite order statistics
    $v_{(1)} = 0 < v_{(2)} = 2$, and $p = 3/5 \in (0, 1)$, where for candidate $y = 1 \in (0, 2)$
    the two-point threshold disagrees pointwise at $u = 1/2$ and gives inclusion probability
    $1 - p = 2/5 \ne 4/5$ under $U_t \sim \mathrm{Unif}([0,1])$.
- **Formal repair**: `Papers.arxiv_2602_10018.mem_pemiRandSetMC_covariate_iff`
  (`CovariateAndConformal.lean`) establishes the exact pointwise characterization of
  $\widehat{\mathcal{C}}_{\alpha,t}^{\mathrm{rand}}(\Pi_t^{(M)})$ for all $y \in \mathcal{Y}$ and
  $u \in \mathbb{R}$, together with the upper-quantile exclusion bound
  `Papers.arxiv_2602_10018.not_mem_pemiRandSetMC_of_orderStatistic_lt`.

---

### 3. Proposition 3 (`prop: earlier outcome partition`, `instantiation.tex:241–268`, `appendix.tex:860–892`): Earlier-Outcome Reference Set

- **Source statement (`instantiation.tex:241–268`, `appendix.tex:860–892`, `arXiv:2602.10018v1`)**:
  Under the selection rule $\widehat{\mu}(X_t) \ge \mathrm{wQ}(1 - \beta; \{Y_i\}_{i=1}^{t-1})$,
  Equation (`eq: ref set of open intervals`) defines the interval-wise reference set as
  $$\widehat{R}_t^{(j)} = \{\pi \in \Pi_t^{(M)} : \widehat{\mu}(X_{\pi(t)}) \le \widehat{\mu}_{(j-1)},\, p_\pi^{(1)} \le \alpha\} \cup \{\pi \in \Pi_t^{(M)} : \widehat{\mu}(X_{\pi(t)}) \ge \widehat{\mu}_{(j)},\, p_\pi^{(0)} \le \alpha\} \cup \{\pi_0\},$$
  with $p_\pi^{(k)} = (\sum_{1 \le i \le t-1,\, i \ne \pi^{-1}(t)} w_i \mathbf{1}\{Y_{\pi(i)} \ge \widehat{\mu}(X_{\pi(t)})\} + w_{\pi^{-1}(t)} k) / \sum_{i=1}^{t-1} w_i$.
- **Note**: Three distinct issues prevent $\widehat{R}_t^{(j)}$ from equaling
  $\widehat{R}_t(y; \Pi_t^{(M)})$ on $y \in I_j$:
  1. **Threshold parameter ($\alpha$ vs. $\beta$)**: `eq: ref set of open intervals` compares
     $p_\pi^{(k)}$ to the prediction miscoverage level $\alpha$ instead of the selection quantile
     parameter $\beta$.
  2. **Permutations fixing $t$**: When $\pi \in \Pi_t^{(M)} \setminus \{\pi_0\}$ satisfies
     $\pi(t) = t$ and $\widehat{\mu}(X_t) \in I_j = (\widehat{\mu}_{(j-1)}, \widehat{\mu}_{(j)})$,
     neither $\widehat{\mu}(X_{\pi(t)}) \le \widehat{\mu}_{(j-1)}$ nor
     $\widehat{\mu}(X_{\pi(t)}) \ge \widehat{\mu}_{(j)}$ holds, so the two-branch union omits
     $\pi$ even when $S_t^y(\pi) = 1$.
  3. **Tie inequality ($\ge$ vs. $>$)**: For non-negative weights with positive sum and
     $\beta \in [0, 1)$, $\widehat{\mu}(X_t) \ge \mathrm{wQ}(1 - \beta; \{Y_i\}_{i=1}^{t-1})$ is
     equivalent to $(\sum_{i=1}^{t-1} w_i \mathbf{1}\{Y_i > \widehat{\mu}(X_t)\}) / (\sum_{i=1}^{t-1} w_i) \le \beta$
     with **strict** inequality $>$, not $\ge$; boundary ties $Y_i = \widehat{\mu}(X_t)$ break the
     non-strict formula in `appendix.tex:865`.
- **Formal counterexamples**:
  - `Papers.arxiv_2602_10018.prop_earlier_outcome_alpha_vs_beta_counterexample` (`Counterexamples.lean`),
  - `Papers.arxiv_2602_10018.prop_earlier_outcome_fix_last_counterexample` (`Counterexamples.lean`),
  - `Papers.arxiv_2602_10018.prop_earlier_outcome_nonstrict_ge_counterexample` (`Counterexamples.lean`).
- **Formal repair**: `Papers.arxiv_2602_10018.earlierOutcomePValue_eq`,
  `Papers.arxiv_2602_10018.earlierOutcomeRefInterval`,
  `Papers.arxiv_2602_10018.prop_earlier_outcome_partition`, and
  `Papers.arxiv_2602_10018.alg3_earlier_outcomes_scc` (`EarlierOutcomes.lean`) establish the
  exact partition equality and finite-sample selection-conditional coverage using $\beta$, strict
  $>$, and explicit handling of permutations with $\pi(t) = t$.

---

### 4. Weighted Conformal $p$-Value Validity (`instantiation.tex:81–85`)

- **Source statement (`instantiation.tex:81–85`, `arXiv:2602.10018v1`)**: For any pre-fixed
  sequence of non-negative weights $\{w_i\}_{i=1}^\infty$ and exchangeable
  $\{(X_i, Y_i, c_i)\}_{i=1}^t$, the text states that the weighted conformal $p$-value
  $$p_t^w = \frac{w_t + \sum_{i=1}^{t-1} w_i \mathbf{1}\{\widehat{F}_i \ge \widehat{F}_t,\, Y_i \le c_i\}}{\sum_{i=1}^t w_i}$$
  is valid, i.e., $\mathbb{P}(p_t^w \le \alpha,\, Y_t \le c_t) \le \alpha$ for all $\alpha \in [0, 1]$.
- **Note**: While this validity holds for equal positive weights (and is not required for
  the selection-conditional coverage of PEMI in Proposition 2 / Algorithm 2, which holds for any
  fixed weight vector), it fails for general non-negative weights under exchangeability when the
  test weight $w_t$ is smaller than earlier weights.
- **Formal counterexample**:
  `Papers.arxiv_2602_10018.weightedConformalPValue_invalid_general_weights`
  (`Counterexamples.lean`) constructs an exchangeable two-point sequence with non-increasing score
  $F(x, y) = x - y$, strictly positive weights $w = (10, 1)$, and $\alpha = 1/11 \in [0, 1]$ for
  which $\mathbb{P}(p_2^w \le 1/11,\, Y_2 \le c_2) = 1/2 > 1/11$.
- **Formal repair**: `Papers.arxiv_2602_10018.weightedConformalPValue_valid_equal_weights`
  (`CovariateAndConformal.lean`) proves finite-sample validity under equal positive weights
  $w_i \equiv c_0 > 0$.

## Source & Attribution

- **Title**: *Online Selective Conformal Prediction with Asymmetric Rules: A Permutation Test Approach*
- **Author(s)**: Mingyi Zheng, Ying Jin
- **Copyright**: Copyright © 2026 Mingyi Zheng, Ying Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.10018 (`arXiv:2602.10018v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
