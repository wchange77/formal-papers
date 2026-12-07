# Formalization of *"On the Optimality of the Median-of-Means Estimator under Adversarial Contamination"* (`arXiv:2510.07867v1`)

## Source & Attribution

- **Title**: *On the Optimality of the Median-of-Means Estimator under Adversarial Contamination*
- **Author(s)**: Xabier de Juan, Santiago Mazuelas
- **Copyright**: Copyright © 2025 Xabier de Juan, Santiago Mazuelas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07867 (`arXiv:2510.07867v1`); DOI: https://doi.org/10.52202/085713-1138; NeurIPS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This folder contains the Lean 4 formalization of every mathematical definition, lemma, and theorem in Xabier de Juan and Santiago Mazuelas, *"On the Optimality of the Median-of-Means Estimator under Adversarial Contamination"* (`arXiv:2510.07867v1`, NeurIPS 2025, DOI `10.52202/085713-1138`). All declarations reside in `namespace Papers.arxiv_2510_07867` and are proved exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the higher-order (moment-matched) Berry–Esseen inequality for bounded-density sub-Gaussian distributions (`Appendix A.5`, originally cited in the paper via Johnston `arXiv:2305.18138`, Theorem 1.1).

Six minor statement discrepancies in `arXiv:2510.07867v1` are repaired and documented with verified counterexamples on canonical distributions in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv-2510.07867.lean](Papers/arxiv_2510_07867/): Root umbrella re-exporting all submodules below.
- [Defs.lean](Papers/arxiv_2510_07867/Defs.lean): Adversarial $\alpha$-contamination (`IsSampleAlphaContaminated`, `IsAlphaContaminated`), disjoint block partitions (`IsDisjointBlockFamily`), Median-of-Means (`blockSampleMean`, `medianOfMeans`), centered block-average law/CDF/quantile (`centeredMeanLaw`, `centeredMeanCdf`, `centeredMeanQuantile`), normal approximation gap (`normalApproxGap`), and all distribution classes (`MemFiniteMomentClass`, `MemSubExponentialClass`, `MemSubGaussianClass`, `MemMomentMatchedSubGaussianClass`, `IsMeanSymmetric`, `MemLinearQuantileSymmetricClass`).
- [HeavyTails.lean](Papers/arxiv_2510_07867/HeavyTails.lean): Empirical quantile concentration (`Lemma A.1`), quantile master bound (`Theorem 3.1`), finite-variance and infinite-variance upper bounds (`Theorem 3.2`, `Theorem 3.3`), and symmetric linear-quantile upper bound (`Theorem 5.1`), plus Gaussian inhabitation of $\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$.
- [FastBerryEsseen.lean](Papers/arxiv_2510_07867/FastBerryEsseen.lean): Classical Berry–Esseen specialization (`Appendix A.4`), first-principles fast higher-order Berry–Esseen inequality (`Appendix A.5`), Gaussian inhabitation (`memSubGaussianClass_gaussianReal`, `memSubExponentialClass_gaussianReal`, `memMomentMatchedSubGaussianClass_gaussianReal`), and non-Gaussian smooth bimodal witness (`bimodalSmoothRademacher`).
- [LightTails.lean](Papers/arxiv_2510_07867/LightTails.lean): Linear bound on standard normal quantiles near $1/2$ (`stdNormalQuantile_one_half_add_le_three_mul`), normal-gap MoM concentration (`Lemma A.2`), sub-exponential upper bound (`Theorem 4.1`), and moment-matched sub-Gaussian upper bound (`Theorem 4.3`).
- [LowerBoundsCore.lean](Papers/arxiv_2510_07867/LowerBoundsCore.lean): Uniform random-$s$ adversarial outlier space (`UniformAttackSpace`, `uniformAttackMeasure`, `attackShiftSample`), low-clean-block hit concentration (`Lemma B.1`), and deterministic order-statistic shift.
- [LowerBoundsCdf.lean](Papers/arxiv_2510_07867/LowerBoundsCdf.lean): Binomial tail lower bounds near $1/2$ and general CDF-based MoM lower bounds for all $C_1 > 3$ (`Lemma B.2`).
- [LowerBounds.lean](Papers/arxiv_2510_07867/LowerBounds.lean): Finite-variance lower bound (`Theorem 3.4`) and unconditional negative-exponential sub-exponential lower bound (`Theorem 4.2`).
- [Counterexamples.lean](Papers/arxiv_2510_07867/Counterexamples.lean): Genuine-carrier counterexamples for Errata E1–E5.
- [CounterexamplesDensity.lean](Papers/arxiv_2510_07867/CounterexamplesDensity.lean): Uniform bimodal mixture `bimodalUniform` counterexample for Erratum E6.

## Paper-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) |
| --- | --- | --- |
| Def. 2.1 (`paper.tex:94-99`) | $\alpha$-contamination model (repaired, E1) | `IsSampleAlphaContaminated`, `IsAlphaContaminated` |
| Sec. 2.3 (`paper.tex:143-153`) | Disjoint blocks and MoM estimator | `IsDisjointBlockFamily`, `blockSampleMean`, `medianOfMeans` |
| Def. 3.1 (`paper.tex:161-169`) | Centered block average, CDF, quantile | `centeredMeanLaw`, `centeredMeanCdf`, `centeredMeanQuantile` |
| Lemma A.1 (`apendice.tex:13-33`) | Order statistic / quantile concentration | `orderStatistic_le_quantile_prob`, `quantile_le_orderStatistic_prob` |
| Thm. 3.1 (`paper.tex:174-185`) | General MoM quantile bound (repaired, E2) | `mom_error_le_quantile_prob`, `mom_error_le_quantile_prob_of_dvd` |
| Thm. 3.2 (`paper.tex:221-233`) | Finite-variance ($\mathcal{P}_2$) upper bound | `heavyTailBlockCount`, `finiteVarMomConst`, `isTheta_finiteVarMomConst`, `mom_finite_variance_upper_bound` |
| Thm. 3.3 (`paper.tex:282-294`) | Infinite-variance ($\mathcal{P}_{1+r}$) upper bound | `infiniteVarMomConst`, `isTheta_infiniteVarMomConst`, `mom_infinite_variance_upper_bound` |
| Lemma B.1 (`apendice.tex:340-347`) | Low-clean-block hit probability (repaired, E4) | `contaminated_low_blocks_prob_pos`, `contaminated_low_blocks_prob_pos_of_dvd` |
| Lemma B.2 (`apendice.tex:411-419`) | CDF-based MoM lower bound (repaired, E4) | `mom_lower_bound_of_cdf_le`, `mom_lower_bound_of_cdf_le_of_dvd` |
| Thm. 3.4 (`paper.tex:339-347`) | Finite-variance lower bound (repaired, E5) | `mom_finite_variance_lower_bound` |
| Def. A.1 (`apendice.tex:230-237`) | Normal approximation gap $g(m)$ | `stdNormalCdf`, `normalApproxGap` |
| Lemma A.2 (`apendice.tex:240-248`) | MoM bound via $g(m)$ (repaired, E2–E3) | `mom_error_le_normalApproxGap_prob`, `mom_error_le_normalApproxGap_prob_of_dvd` |
| Sec. 4.1 (`paper.tex:383-384`) | Sub-exponential class $\mathcal{P}_{\mathrm{SE}}$ | `MemSubExponentialClass` |
| Thm. 4.1 (`paper.tex:386-395`) | Sub-exponential ($\mathcal{P}_{\mathrm{SE}}$) upper bound | `mom_subexponential_upper_bound` |
| Thm. 4.2 (`paper.tex:408-415`) | Sub-exponential ($\mathcal{P}_{\mathrm{SE}}$) lower bound | `negExpOne`, `memSubExponentialClass_negExpOne`, `mom_subexponential_lower_bound` |
| Sec. 4.2 (`paper.tex:430-431`) | Sub-Gaussian class $\mathcal{P}_{\mathrm{SG}}$ | `MemSubGaussianClass` |
| Def. 4.1 (`paper.tex:437-443`) | Moment-matched class $\mathcal{P}_{\mathrm{SG}}^s$ (repaired, E6) | `MemMomentMatchedSubGaussianClass` |
| Thm. 4.3 (`paper.tex:447-455`) | Moment-matched sub-Gaussian upper bound (repaired, E6) | `normalApproxGap_le_of_memMomentMatchedSubGaussianClass`, `mom_subgaussian_moment_matched_upper_bound` |
| Def. 5.1 (`paper.tex:467-477`) | Symmetric linear-quantile class $\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$ | `IsMeanSymmetric`, `MemLinearQuantileSymmetricClass` |
| Thm. 5.1 (`paper.tex:490-500`) | Symmetric class upper bound | `symMomConst`, `mom_symmetric_upper_bound`, `memLinearQuantileSymmetricClass_gaussianReal` |

## Notes on Scope and Modeling Details

- **Repaired statement discrepancies (E1–E6):** All six statement discrepancies identified in `arXiv:2510.07867v1` are logged in [Formalization Notes](#formalization-notes), proved false in their literal unguarded forms by concrete counterexamples in `Counterexamples.lean` and `CounterexamplesDensity.lean`, and resolved cleanly without compromising any main theorem.
- **Explicit positivity of $\alpha$ in Theorems 4.1 and 4.3:** Both `mom_subexponential_upper_bound` and `mom_subgaussian_moment_matched_upper_bound` require `0 < α` explicitly so that the block count $k = \lceil \xi \alpha^{\dots} n \rceil \ge 1$ is well-defined (`NeZero k`).
- **Typographical note in `apendice.tex:314`:** In the proof of Theorem 4.3, `apendice.tex:313` states $g(m) \le \tilde C_3 / m^{(s-1)/2}$ while line 314 momentarily prints $m^{s-1}$ inside the threshold $\delta > 2\exp(-2k(1/3 - \alpha m - \tilde C_3 / m^{s-1})^2)$ before recovering $\delta > 2\exp(-\xi n^{(s-1)/(s+1)}/18)$ at line 325. The formal proof uses the sharp bound $g(m) \le C_3 / m^{(s-1)/2}$ directly.
- **Informal Student's-$t$ remark (`paper.tex:480-481`):** Theorem 5.1 (`mom_symmetric_upper_bound`) is proved uniformly over all distributions in `MemLinearQuantileSymmetricClass ε₀ c`, and Gaussian membership is formally verified (`memLinearQuantileSymmetricClass_gaussianReal`). Verifying the uniform-in-$m$ linear quantile condition for Student's-$t$ distributions mentioned informally in prose (`paper.tex:480-481`) is not mechanized here.
- **Empirical simulations (Appendix C, `apendice.tex:553-779`):** Appendix C (`Table 2`, `plots/{plot1,plot2,plot5,SG2}.eps`) reports Monte Carlo error experiments (note that `apendice.tex:573` evaluates $\gamma = 3$ numerically while Theorems 3.2 and 3.3 in `paper.tex:227, 288` assume $\gamma \in (2, 2.5]$). Empirical simulation code and plots are outside the scope of the Lean formalization.

## Formalization Notes

This document records mathematical discrepancies between literal statements in Xabier de Juan and Santiago Mazuelas, *"On the Optimality of the Median-of-Means Estimator under Adversarial Contamination"* (`arXiv:2510.07867v1`, NeurIPS 2025), and the sound statements formalized in `Papers.arxiv_2510_07867`. Each discrepancy below is accompanied by a verified counterexample on canonical distributions in `Papers/arxiv-2510.07867/Counterexamples.lean` or `Papers/arxiv-2510.07867/CounterexamplesDensity.lean` and a repair that preserves all downstream theorems in the paper.

---

### E1. Literal Adversarial Contamination Definition (`paper.tex:94-99`, Definition 2.1)

- **Source text (`arXiv:2510.07867v1`, `paper.tex:94-99`, Definition 2.1):** States that $X_1, \dots, X_n$ are $\alpha$-contaminated if there exist i.i.d. $X_1^*, \dots, X_n^* \sim \mathrm{p}$ and indices $1 \le i_1 < \dots < i_r \le n$ with $r \le (1-\alpha)n$ such that $\{X_{i_1}, \dots, X_{i_r}\} \subseteq \{X_1^*, \dots, X_n^*\}$.
- **Issue:**
  1. The inequality $r \le (1-\alpha)n$ allows taking $r = 1$ or $r = 0$, leaving nearly all or all coordinates unrestricted.
  2. Even if $r \le (1-\alpha)n$ is corrected to $r \ge (1-\alpha)n$, set inclusion allows repeating a single clean value $X_1^*$ across all $n$ coordinates.
- **Counterexamples (`Counterexamples.lean`):**
  - `Papers.arxiv_2510_07867.counterexample_def21_r_le_allows_all_corrupted` ($r = 1$, $p = \mathcal{N}(0, 1)$, $\alpha = 1/4$, $n = k = 4$) and `Papers.arxiv_2510_07867.counterexample_def21_r_zero_allows_all_corrupted` ($r = 0$) satisfy the literal predicate `IsLiteralDef21Contaminated` while forcing $\widehat{\mu}_{\mathrm{MoM}} > 10^5$ everywhere.
  - `Papers.arxiv_2510_07867.counterexample_def21_set_inclusion` exhibits $p = \mathcal{N}(0, 1)$, $\alpha = \delta = 1/100$, $n = k = 10000$, $r = n \ge (1-\alpha)n$ with $X_j = X_1^*$ for every $j$, satisfying set inclusion while violating Theorem 3.1's high-probability bound.
- **Repair:** Following the prose intent (`paper.tex:92, 194-195`), `IsSampleAlphaContaminated` and `IsAlphaContaminated` (`Defs.lean`) require coordinatewise equality $X_j(\omega) = X_j^*(\omega)$ for all $j$ in a subset of cardinality $\ge (1-\alpha)n$ (equivalently $|\{j : X_j(\omega) \ne X_j^*(\omega)\}| \le \alpha n$).

---

### E2. Theorem 3.1 & Lemma A.2: $\alpha m$ vs. $\alpha n / k$ When $k \nmid n$ (`paper.tex:177-184`; `apendice.tex:88-106, 243`)

- **Source text (`arXiv:2510.07867v1`, `paper.tex:177-184`, Theorem 3.1; `apendice.tex:243`, Lemma A.2):** Writes $\alpha m$ (where $m = \lfloor n/k \rfloor$) in place of $\alpha n / k$ inside the confidence threshold $\delta > 2\exp(-2k(1/2 - \alpha m)^2)$ and the quantile levels $1/2 \pm (\sqrt{\log(2/\delta)/(2k)} + \alpha m)$.
- **Issue:** Up to $\alpha n$ contaminated samples can disturb up to $\alpha n$ of the $k$ blocks, so the block-level contamination fraction is $\alpha n / k$, not $\alpha \lfloor n / k \rfloor$. When $k \nmid n$, $\alpha \lfloor n/k \rfloor < \alpha n / k$, making the literal quantile interval too narrow.
- **Counterexample (`Counterexamples.lean`):** `Papers.arxiv_2510_07867.counterexample_thm31_literal_alpha_m_of_not_dvd` takes $n = 199$, $k = 100$ ($m = 1$), $\alpha = 49/199$, $\delta = 1/5$, and $p = \frac{9}{10}\delta_{-1} + \frac{1}{10}\delta_9$, where the literal bound equals $1$ while $\mathbb{P}[|\widehat{\mu}_{\mathrm{MoM}} - \mu_p| \le 1] \le 6(9/10)^{50} < 4/5 = 1 - \delta$.
- **Repair:** `mom_error_le_quantile_prob` (`HeavyTails.lean`) and `mom_error_le_normalApproxGap_prob` (`LightTails.lean`) use the exact block-contamination fraction $\alpha n / k$, with specializations `mom_error_le_quantile_prob_of_dvd` and `mom_error_le_normalApproxGap_prob_of_dvd` recovering $\alpha m$ under $k \mid n$. All downstream upper bounds (`mom_finite_variance_upper_bound`, `mom_infinite_variance_upper_bound`, `mom_subexponential_upper_bound`, `mom_subgaussian_moment_matched_upper_bound`, `mom_symmetric_upper_bound`) hold under the repaired fraction.

---

### E3. Lemma A.2: Missing Sign Condition $\alpha n / k + g(m) < 1/3$ (`apendice.tex:243`)

- **Source text (`arXiv:2510.07867v1`, `apendice.tex:243`, Lemma A.2):** States $\delta > 2\exp(-2k(1/3 - \alpha m - g(m))^2)$ without requiring $\alpha n / k + g(m) < 1/3$.
- **Issue:** In `apendice.tex:265`, the proof invokes $\sqrt{\log(2/\delta)/(2k)} + \alpha m + g(m) < 1/3$ "by hypothesis", which does not follow from $\delta > 2\exp(-2k(1/3 - \alpha m - g(m))^2)$ when $1/3 - \alpha m - g(m) \le 0$.
- **Counterexample (`Counterexamples.lean`):** `Papers.arxiv_2510_07867.counterexample_lemma_A2_missing_sign_cond` shows that without $\alpha n / k + g(m) < 1/3$, no universal constant $C > 0$ can satisfy Lemma A.2's conclusion, even with $k = n$ ($m = 1$) and $2\alpha n < k$.
- **Repair:** `mom_error_le_normalApproxGap_prob` and `mom_error_le_normalApproxGap_prob_of_dvd` (`LightTails.lean`) include $\alpha n / k + g(m) < 1/3$ (respectively $\alpha m + g(m) < 1/3$). Theorems 4.1 and 4.3 explicitly establish this inequality for $\alpha < \alpha_{\max}(\xi)$ and all sufficiently large $m$, so both theorems remain valid as stated (with $0 < \alpha$).

---

### E4. Lemma B.1 and Lemma B.2: Missing $2\alpha n < k$ Hypothesis and Lemma B.1 $k \nmid n$ Threshold (`apendice.tex:340-454`)

- **Source text (`arXiv:2510.07867v1`, `apendice.tex:340-408`, Lemma B.1 and `apendice.tex:411-454`, Lemma B.2):** Claims that for any $C_1 > 3$ and $\alpha \ge 1/n$, the uniform random-$(\alpha n)$ attack hits strictly more than $\alpha n / C_1$ of the $\lceil k/2 \rceil$ lowest clean-mean blocks with probability $> C_2 > 0$ (Lemma B.1), and deduces the CDF-based MoM lower bound (Lemma B.2).
- **Issues:**
  1. The hypothesis $2\alpha n < k$ (equivalently $m < 1/(2\alpha)$ used in `apendice.tex:390, 407`) is omitted from both lemma statements. When $2\alpha n \ge k$, the event $\{Z_\alpha > \alpha n / C_1\}$ can be empty.
  2. In Lemma B.1 (`apendice.tex:380-388`), the calculation conflates $m = \lfloor n/k \rfloor$ with $n/k$. When $k \nmid n$, $k m < n$ can drop by nearly a factor of $2$ (e.g. $m = 1$ with $n = 2k - 1$), reducing $\mathbb{E}[Z_\alpha]$ to $\frac{1}{2}(1 - e^{-1/2})$ and raising the universal threshold on $C_1$ for $\{Z_\alpha > \alpha n / C_1\}$ from $1 / (1 - e^{-1/2}) < 3$ to $4 / (1 - e^{-1/2}) \approx 10.17$.
- **Counterexamples (`Counterexamples.lean`):**
  - `Papers.arxiv_2510_07867.counterexample_lemma_B1_missing_two_alpha_n_lt_k` ($k = 2$, $\alpha = 1/2$, $n = 2\lceil 2 C_1 \rceil$) gives $Z_\alpha \le 1 < 2 \le \alpha n / C_1$ identically for every $C_1 > 3$.
  - `Papers.arxiv_2510_07867.counterexample_lemma_B1_not_dvd_threshold` ($k = 2s + 1$, $n = 4s + 1$, $\alpha = s/n$, $C_1 = 3.1 > 3$) shows that for every atomless probability measure $p$, every $\varepsilon > 0$, and sufficiently large $s$, $\mathbb{P}[Z_\alpha > \alpha n / 3.1] < \varepsilon$ for every disjoint equal-size block family.
- **Repair:** `LowerBoundsCore.lean` proves both the exact-divisibility Lemma B.1 (`contaminated_low_blocks_prob_pos_of_dvd`, $C_1 > 3$, requiring $2\alpha n < k$, $k \mid n$, $\alpha n \in \mathbb{N}$) and the general Lemma B.1 (`contaminated_low_blocks_prob_pos`, $2\alpha n < k$ and $C_1 > 4 / (1 - e^{-1/2})$). In `LowerBoundsCdf.lean`, Lemma B.2 (`mom_lower_bound_of_cdf_le` and `mom_lower_bound_of_cdf_le_of_dvd`) is proved for **all** $C_1 > 3$ under $2\alpha n < k$ without requiring $k \mid n$ or $\alpha n \in \mathbb{N}$, because the CDF shift $k \alpha m / C_1$ scales with $k m$ alongside $\mathbb{E}[Z_\alpha]$ (with a direct clean-median binomial lower bound for $\alpha n < 8$).

---

### E5. Theorem 3.4: Distribution-Independent $\alpha_{\max}$ Over All $\mathrm{p} \in \mathcal{P}_3$ (`paper.tex:339-347`; `apendice.tex:458-486`)

- **Source text (`arXiv:2510.07867v1`, `paper.tex:339-347`, Theorem 3.4):** Claims there exist positive constants $C, \alpha_{\max}$ independent of $\mathrm{p} \in \mathcal{P}_3$ such that for every $\mathrm{p} \in \mathcal{P}_3$ and $\alpha < \alpha_{\max}$, some attack achieves $|\widehat{\mu}_{\mathrm{MoM}} - \mu_{\mathrm{p}}| \ge C \sigma_{\mathrm{p}} \sqrt{\alpha}$ with constant probability.
- **Issue:** In `apendice.tex:460-469`, $\alpha_{\max} = (32 C_1 \tilde{C} \gamma^{3/2})^{-2}$ depends on the Berry–Esseen constant $\tilde{C} \asymp \mathbb{E}|X - \mu_{\mathrm{p}}|^3 / \sigma_{\mathrm{p}}^3$, which is finite for each individual $\mathrm{p} \in \mathcal{P}_3$ but unbounded across $\mathcal{P}_3$.
- **Counterexample (`Counterexamples.lean`):** `Papers.arxiv_2510_07867.counterexample_thm34_p_dependent_alpha_max` shows that for any $\gamma \in (2, 5/2]$ and any proposed $(p_0, C, \alpha_{\max})$ with $p_0, C, \alpha_{\max} > 0$, choosing the sparse symmetric three-point law $p_q = (1 - q)\delta_0 + \frac{q}{2}\delta_{-1/\sqrt{q}} + \frac{q}{2}\delta_{1/\sqrt{q}} \in \mathcal{P}_3$ with small $q > 0$ yields $\mu_p = 0$, $\sigma_p = 1$, and $\mathbb{P}[|\widehat{\mu}_{\mathrm{MoM}} - \mu_p| \ge C \sigma_p \sqrt{\alpha}] < p_0$ under every $\alpha$-contaminated attack.
- **Repair:** `mom_finite_variance_lower_bound` (`LowerBounds.lean`) adds a uniform standardized third-moment ratio bound `absCentralMoment p 3 ≤ K * distStdDev p ^ 3` (`K > 0`), under which $(p_0, C, \alpha_{\max})$ depend only on $(\gamma, K)$.

---

### E6. Definition 4.1 & Theorem 4.3: Missing Standardized Density Bound for Fast Berry–Esseen (`paper.tex:437-455`; `apendice.tex:304-327`)

- **Source text (`arXiv:2510.07867v1`, Definition 4.1 at `paper.tex:437-443` and Theorem 4.3 at `paper.tex:447-455`):** Defines $\mathcal{P}_{\mathrm{SG}}^s$ as all absolutely continuous $\mathrm{p} \in \mathcal{P}_{\mathrm{SG}}$ matching the first $s \ge 3$ standardized Gaussian moments (Definition 4.1), and claims uniform constants $C(\xi), \alpha_{\max}(\xi)$ depending only on $(\xi, s, c)$ (Theorem 4.3, via Johnston `arXiv:2305.18138`, Theorem 1.1).
- **Issue:** Johnston's $O(m^{-(s-1)/2})$ Berry–Esseen theorem requires a uniform bound $M > 0$ on the Lebesgue density of the standardized random variable $(X - \mu_{\mathrm{p}}) / \sigma_{\mathrm{p}}$ (as well as $\sigma_{\mathrm{p}} > 0$). Mere absolute continuity allows arbitrarily sharp density spikes, destroying both the uniform $O(m^{-(s-1)/2})$ normal approximation rate and the uniform $\alpha^{s/(s+1)}$ MoM bound.
- **Counterexamples (`CounterexamplesDensity.lean`):**
  - `Papers.arxiv_2510_07867.bimodalUniform_mem_unguarded_class` and `Papers.arxiv_2510_07867.bimodalUniform_not_le_smul_volume` show that the uniform mixture $p_\eta = \frac{1}{2}\mathrm{Unif}(-1-\eta, -1+\eta) + \frac{1}{2}\mathrm{Unif}(1-\eta, 1+\eta)$ ($\eta \in (0, 1]$) is absolutely continuous, belongs to $\mathcal{P}_{\mathrm{SG}}(2)$ with $1 \le \sigma_{p_\eta} \le 2$, is symmetric, and matches the first three Gaussian moments, while failing any density bound $M > 0$ as $\eta \to 0$.
  - `Papers.arxiv_2510_07867.normalApproxGap_bimodalUniform_ge` and `Papers.arxiv_2510_07867.counterexample_johnston_rate_without_density_bound` prove $g(m) \ge 1/(8\sqrt{m})$ for odd $m$ at $\eta = 1/(4m)$, refuting any uniform $O(m^{-1})$ rate without a density bound.
  - `Papers.arxiv_2510_07867.counterexample_thm43_without_density_bound` proves that for $s = 3$ and any proposed $(\xi, C, \alpha_{\max})$, Theorem 4.3 fails over the unguarded class.
- **Repair:** `MemMomentMatchedSubGaussianClass s c M` (`Defs.lean`) adds `stdDev_pos : 0 < distStdDev p` and the standardized density bound `p.map (fun x ↦ (x - distMean p) / distStdDev p) ≤ ENNReal.ofReal M • volume`, under which both `normalApproxGap_le_of_memMomentMatchedSubGaussianClass` (`FastBerryEsseen.lean`) and `mom_subgaussian_moment_matched_upper_bound` (`LightTails.lean`) are proved unconditionally under standard Lean axioms, and inhabited by both Gaussians (`memMomentMatchedSubGaussianClass_gaussianReal`) and non-Gaussian smooth mixtures (`memMomentMatchedSubGaussianClass_bimodalSmoothRademacher`).
