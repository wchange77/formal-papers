# Privacy Leakage over Dependent Attributes in One-Sided Differential Privacy (`arXiv:2112.09771v1`)

Lean 4 formalization of `arXiv:2112.09771v1` (*Privacy Leakage over Dependent Attributes in One-Sided Differential Privacy*, Phillip Lee and Kevin Smith, 2021). Every definition, lemma, theorem, corollary, mutual-information identity, and optimization property in the paper is formalized inside `namespace Papers.arxiv_2112_09771` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or conditional conjecture hypotheses.

## Formalization Notes

The notes below record three minor prose and inequality discrepancies encountered while formalizing `arXiv:2112.09771v1` (*Privacy Leakage over Dependent Attributes in One-Sided Differential Privacy*, Phillip Lee and Kevin Smith, 2021) under standard Lean axioms, together with the amended Lean statements and verified counterexamples in `namespace Papers.arxiv_2112_09771`.

### 1. Exponent Sign Typo in Prose Following Theorem 1 (`main.tex`, line 34)

- **Source location**: `main.tex`, line 34 (`arXiv:2112.09771v1`, Section V, prose immediately following Eq. (2) of Theorem 1).
- **Source statement**: *"In other words, $r_{i}$ will be released with probability $1 - e^{\epsilon_{i}}$ if $r_{i}$ is not sensitive."*
- **Note**: Under Definition 2 (`Model.tex`), the privacy parameter satisfies $\epsilon_i > 0$ and a non-sensitive record is released with probability $1 - e^{-\epsilon_i}$. With a positive exponent, $1 - e^{\epsilon_i} < 0$ for every $\epsilon_i > 0$, so $1 - e^{\epsilon_i}$ cannot be a probability. Eq. (1) and Eq. (2) in Theorem 1 themselves correspond to suppression probability $e^{-\epsilon_i}$ and release probability $1 - e^{-\epsilon_i}$.
- **Formalization & counterexample**:
  - Definition `osdprrPMF` (`Papers/arxiv_2112_09771/Model.lean`) uses the release probability $1 - e^{-\epsilon_i}$ from Definition 2 on $\epsilon_i \ge 0$, and `osdprr_posterior_ratio` / `osdprr_repeated_posterior_ratio` (`Papers/arxiv_2112_09771/SingleQuery.lean`) prove Eq. (1) and Eq. (2).
  - Theorem `osdprr_release_prob_sign_counterexample` (`Papers/arxiv_2112_09771/SingleQuery.lean`) proves that for every $\epsilon > 0$, $1 - e^\epsilon < 0 < 1 - e^{-\epsilon}$ while `osdprrDiscreteKernel P ε r (released r) = 1 - Real.exp (-ε)` whenever `P r = 1`.

### 2. Boundary Case $\epsilon_i = 0$ in Strict Attenuation Inequality for $f_1^{(ij)}(\epsilon_i)$ (`main.tex`, line 170)

- **Source location**: `main.tex`, line 170 (`arXiv:2112.09771v1`, Section V-B, discussion following Theorem 4).
- **Source statement**: *"For the case when $\delta_{1}^{(ij)} < \delta_{2}^{(ij)}$, $f_{1}^{(ij)}(\epsilon_{i}) < 1$ for all $\epsilon_{i} \geq 0$."*
- **Note**: By Eq. (17), $f_1^{(ij)}(\epsilon_i) = \frac{\delta_1^{(ij)}(e^{\epsilon_i} - 1) + 1}{\delta_2^{(ij)}(e^{\epsilon_i} - 1) + 1}$. At the boundary $\epsilon_i = 0$ (also noted in `main.tex`, line 97), $e^0 - 1 = 0$ and therefore $f_1^{(ij)}(0) = 1$ regardless of $\delta_1^{(ij)}$ and $\delta_2^{(ij)}$. Strict inequality $f_1^{(ij)}(\epsilon_i) < 1$ holds for $\epsilon_i > 0$ (matching the standing $\epsilon > 0$ regime of Definition 2), while weak inequality $f_1^{(ij)}(\epsilon_i) \le 1$ holds for all $\epsilon_i \ge 0$.
- **Formalization & counterexample**:
  - `suppressionLeakageFactor_lt_one_of_lt` (`Papers/arxiv_2112_09771/Collusion.lean`) proves $f_1^{(ij)}(\epsilon) < 1$ for $0 \le \delta_1 < \delta_2$ and $\epsilon > 0$, and `suppressionLeakageFactor_le_one_of_le` proves $f_1^{(ij)}(\epsilon) \le 1$ for $\epsilon \ge 0$.
  - `not_forall_nonneg_suppressionLeakageFactor_lt_one` (`Papers/arxiv_2112_09771/Collusion.lean`) refutes $\forall \epsilon \ge 0,\, f_1^{(ij)}(\epsilon) < 1$ via $\epsilon = 0$.

### 3. Reversed Inequality Regime for Release Leakage Factor $f_2^{(ij)}$ (`main.tex`, lines 170–171)

- **Source location**: `main.tex`, lines 170–171 (`arXiv:2112.09771v1`, Section V-B, discussion following Theorem 4).
- **Source statement**: After noting that $\delta_1^{(ij)} < \delta_2^{(ij)}$ allows $f_1^{(ij)}(\epsilon_i) e^{\epsilon_j}$ to cancel toward $1$, the text adds: *"Similarly, the same argument can be made when $\delta_{1}^{(ij)} < \delta_{2}^{(ij)}$ for the term $f_{2}^{(ij)} e^{\epsilon_{j}}$."*
- **Note**: By Eq. (17), $f_2^{(ij)} = \frac{1 - \delta_1^{(ij)}}{1 - \delta_2^{(ij)}}$. Because the signs of $\delta_1^{(ij)}$ and $\delta_2^{(ij)}$ are negated in $1 - \delta_k^{(ij)}$, the inequality direction reverses: whenever $\delta_1^{(ij)} < \delta_2^{(ij)} < 1$, one has $1 - \delta_1^{(ij)} > 1 - \delta_2^{(ij)} > 0$ and hence $f_2^{(ij)} > 1$, so for every $\epsilon_j \ge 0$, $f_2^{(ij)} e^{\epsilon_j} > 1$ (reinforcement rather than cancellation). Attenuation $f_2^{(ij)} < 1$ (allowing $f_2^{(ij)} e^{\epsilon_j}$ to cancel toward $1$) instead holds in the opposite regime $\delta_2^{(ij)} < \delta_1^{(ij)}$ with $\delta_2^{(ij)} < 1$.
- **Formalization & counterexample**:
  - `releaseLeakageFactor_gt_one_of_lt` and `one_lt_releaseLeakageFactor_mul_exp_of_lt` (`Papers/arxiv_2112_09771/Collusion.lean`) prove that whenever $\delta_1 < \delta_2 < 1$ and $\epsilon_j \ge 0$, $1 < f_2^{(ij)}$ and $1 < f_2^{(ij)} e^{\epsilon_j}$, and `exists_colluding_released_reinforcement_witness` (`Papers/arxiv_2112_09771/Collusion.lean`) exhibits a concrete correlated 2-attribute `osdprrPiMeasure` probability space with $\delta_1^{(01)} < \delta_2^{(01)} < 1$ on which, for every choice of strictly positive privacy budgets $\epsilon_0, \epsilon_1 > 0$, the released-suppressed posterior odds strictly exceed the prior odds.
  - `releaseLeakageFactor_lt_one_of_gt` (`Papers/arxiv_2112_09771/Collusion.lean`) proves the repaired attenuation regime: when $\delta_2 < \delta_1$ and $\delta_2 < 1$, $f_2^{(ij)} < 1$.

## Source & Attribution

- **Title**: *Privacy Leakage over Dependent Attributes in One-Sided Differential Privacy*
- **Author(s)**: Phillip Lee, Kevin Smith
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.09771 (`arXiv:2112.09771v1`); arXiv cs.CR (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

- **Axiomatic footprint**: All declarations rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Probability, conditional probability & Markov kernels**: Built on `MeasureTheory.Measure`, `ProbabilityTheory.cond` (`μ[|s]`), `ProbabilityTheory.CondIndepFun`, `ProbabilityTheory.Kernel`, `Measure.compProd`, `PMF`, and `InformationTheory.IsDiscreteMarkovKernel`.
- **Information theory & convexity**: Mutual information, Shannon entropy, conditional entropy, binary entropy, and convexity/concavity are stated directly on `InformationTheory.mutualInfoRV`, `InformationTheory.shannonEntropyRVReal`, `InformationTheory.condEntropyRVReal`, `Real.binEntropy`, `ConvexOn`, and `ConcaveOn`.
- **Statement discrepancies**: Three minor prose/inequality discrepancies in `main.tex` (`arXiv:2112.09771v1`) are documented in `## Formalization Notes` alongside formal counterexamples.

## Section-to-Module Map

| Paper section (`arXiv:2112.09771v1`) | Lean module | Key declarations (`namespace Papers.arxiv_2112_09771`) |
|:--- |:--- |:--- |
| Section III (`Model.tex`): Definition 1, Definition 2; Section V setup (`main.tex`, lines 3–22) | `Papers/arxiv_2112_09771/Model.lean` | `IsExclusionFree`, `isExclusionFree_iff_div`, `Suppressed`, `osdprrPMF`, `osdprrDiscreteKernel`, `isDiscreteMarkovKernel_osdprrDiscreteKernel`, `osdprrKernel`, `osdprrSingleMeasure`, `osdprrPiKernel`, `osdprrPiMeasure`, `osdprrRepeatedKernel`, `osdprrRepeatedMeasure`, `osdprrPiRepeatedKernel`, `osdprrPiRepeatedMeasure`, `releaseIndicator`, `allSuppressedIndicator`, `IsOSDPRRMechanismWeak`, `IsOSDPRRMechanism`, `IsCondMutIndepGiven`, `IsOSDPRRRepeated` |
| Section III (`Model.tex`, lines 6–35): Deterministic suppression vulnerability, exclusion-attack freedom under independence, breakdown on correlated attributes | `Papers/arxiv_2112_09771/ExclusionAttack.lean` | `isExclusionFree_of_cond_le`, `osdprr_isExclusionFree_single`, `osdprr_isExclusionFree_pi`, `correlatedTwoAttrMeasure`, `not_isExclusionFree_of_correlated`, `deterministicSuppression`, `not_isExclusionFree_deterministic_suppression`, `isOSDPRRMechanismWeak_single`, `isOSDPRRMechanism_single` |
| Section V-A (`main.tex`): Lemma 1, Corollary 1, and Eq. (20) discrete conditional independence and multi-attribute / repeated-query kernel factorizations | `Papers/arxiv_2112_09771/ConditionalIndependence.lean` | `IsCondIndepGiven`, `isCondIndepGiven_iff_condIndepFun`, `condProb_sensitivity_eq_of_condProb_release_eq`, `condIndep_sensitivity_of_condIndep_release`, `isOSDPRRMechanismWeak_osdprrPiMeasure`, `isOSDPRRMechanism_osdprrPiMeasure`, `condIndep_osdprrPiMeasure`, `isCondIndepGiven_release_osdprrPiMeasure`, `isOSDPRRRepeated_osdprrRepeatedMeasure`, `isOSDPRRRepeated_osdprrPiRepeatedMeasure`, `condIndep_osdprrPiRepeatedMeasure` |
| Section V & Section V-A (`main.tex`): Theorem 1 (Eq. (1), Eq. (2)), Theorem 2 (+ observations), Corollary 1, Theorem 3 | `Papers/arxiv_2112_09771/SingleQuery.lean` | `osdprr_posterior_ratio`, `osdprr_posterior_ratio_osdprrSingleMeasure`, `osdprr_posterior_ratio_osdprrPiMeasure`, `osdprr_repeated_posterior_ratio`, `osdprr_repeated_posterior_ratio_osdprrRepeatedMeasure`, `osdprr_release_prob_sign_counterexample`, `condSensZeroProb`, `condSensOneProb`, `suppressionLeakageFactor`, `releaseLeakageFactor`, `dependent_posterior_ratio_suppressed`, `dependent_posterior_ratio_suppressed_osdprrPiMeasure`, `suppressionLeakageFactor_zero`, `suppressionLeakageFactor_of_indepFun`, `tendsto_suppressionLeakageFactor_atTop`, `dependent_repeated_posterior_ratio_suppressed`, `dependent_repeated_posterior_ratio_suppressed_osdprrPiRepeatedMeasure`, `dependent_posterior_ratio_released`, `dependent_posterior_ratio_released_osdprrPiMeasure` |
| Section V-B (`main.tex`): Theorem 4 (Eq. (17), Eq. (20)) and cancellation vs. reinforcement regimes | `Papers/arxiv_2112_09771/Collusion.lean` | `colluding_posterior_ratio_general`, `colluding_posterior_ratio_suppressed_suppressed`, `colluding_posterior_ratio_released_suppressed`, `colluding_posterior_ratio_suppressed_suppressed_osdprrPiMeasure`, `colluding_posterior_ratio_released_suppressed_osdprrPiMeasure`, `suppressionLeakageFactor_lt_one_of_lt`, `suppressionLeakageFactor_gt_one_of_gt`, `releaseLeakageFactor_gt_one_of_lt`, `releaseLeakageFactor_lt_one_of_gt`, `exists_colluding_cancellation_witness`, `exists_colluding_released_reinforcement_witness` |
| Section V-C (`main.tex`): Overall leakage (Eq. (21)), closed-form binary-entropy mutual information formulas, utility-privacy optimization & non-convexity/non-concavity | `Papers/arxiv_2112_09771/ParameterOptimization.lean` | `selfPosteriorZeroProb`, `crossPosteriorZeroProbSuppressed`, `crossPosteriorZeroProbReleased`, `toReal_mutualInfoRV_self_osd`, `toReal_mutualInfoRV_self_osd_expanded`, `toReal_mutualInfoRV_self_osdprrPiMeasure`, `toReal_mutualInfoRV_cross_osd`, `toReal_mutualInfoRV_cross_osdprrPiMeasure`, `overallLeakage`, `overallLeakage_eq_osdprrPiMeasure`, `overallLeakage_eq_binEntropy`, `overallLeakage_zero`, `IsLeakageFeasible`, `isLeakageFeasible_zero`, `utilityObjective`, `exists_positive_leakage_feasible_witness`, `not_convexOn_suppressionLeakageFactor`, `not_concaveOn_suppressionLeakageFactor`, `neither_convexOn_nor_concaveOn_suppressionLeakageFactor` |
| Umbrella export | `Papers/arxiv_2112_09771.lean` | Publicly re-exports `Model`, `ExclusionAttack`, `ConditionalIndependence`, `SingleQuery`, `Collusion`, and `ParameterOptimization` |
