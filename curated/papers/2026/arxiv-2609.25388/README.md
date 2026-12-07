# PICPIs: Prediction-Interval-Conditional Prediction Intervals (`arXiv:2609.25388v2`)

Lean 4 formalization of Xuelin Yang, Baihe Huang, Yilong Hou, Guido Imbens, and Michael I. Jordan,
*PICPIs: Prediction-Interval-Conditional Prediction Intervals* (`arXiv:2609.25388v2`).

## Formalization Notes

All items below refer specifically to the compiled text of `arXiv:2609.25388v2`
(*PICPIs: Prediction-Interval-Conditional Prediction Intervals* by Xuelin Yang, Baihe Huang,
Yilong Hou, Guido Imbens, and Michael I. Jordan).

### 1. Boundary Indicator Polarity in Appendix Proof of Theorem 2.2

- **Compiled source location (`arXiv:2609.25388v2`)**:
  Appendix A (Proof of Theorem 2.2; `sections/proofs/proofs_3-alg/proof_thm_algorithm_population.tex`,
  lines 24–27).
- **Note**:
  As a relaxed alternative to Line 6 of Algorithm 1 (population-mode calibration), the printed
  display writes
  $$\hat{\mu}_{[a,b]} \in \left[a + 2\sqrt{\frac{\log(K^2/\delta)}{N_{[a,b]}}}\,\mathbbm{1}\{a=0\},\; b - 2\sqrt{\frac{\log(K^2/\delta)}{N_{[a,b]}}}\,\mathbbm{1}\{b=1\}\right],$$
  which places indicators $\mathbbm{1}\{a=0\}$ and $\mathbbm{1}\{b=1\}$ rather than
  $\mathbbm{1}\{a \neq 0\}$ and $\mathbbm{1}\{b \neq 1\}$. As a consequence:
  1. For `Y ≡ 0`, any `K ≥ 1`, and `0 < δ < 1`, the interval `[0, 1]` has empirical mean `0` while
     the lower bound requires `0 ≥ 0 + 2\sqrt{\log(K^2/\delta)/n} > 0`, so `[0, 1]` is rejected
     rather than accepted.
  2. For strictly interior candidate intervals `[a, b] ⊂ (0, 1)`, both boundary indicators vanish,
     removing the concentration margin completely; hence the literal printed rule can accept
     non-PICPI interior intervals with probability exceeding `δ` even on binary i.i.d. models.
- **Formalized counterexamples**:
  - `Papers.arxiv_2609_25388.eq21_literal_rejects_zero_outcome` (`PopulationValidity.lean`):
    shows `acceptsEq21Literal` rejects `[0, 1]` when `Y = 0`.
  - `Papers.arxiv_2609_25388.eq21_literal_violates_population_validity` (`PopulationValidity.lean`):
    on an explicit binary `Ber(1/8)` model (`n = 2`, `K = 4`, `δ = 1 / 100`, `p ≡ 1 / 2`), the
    interior interval `[1 / 4, 3 / 4]` fails to be a PICPI (`condOutcomeProb = 1 / 8 ∉ [1 / 4, 3 / 4]`),
    yet the literal rule accepts `[1 / 4, 3 / 4]` whenever the two sample outcomes differ (`y₀ ≠ y₁`),
    which happens with probability `2 · (1/8) · (7/8) = 7 / 32 > 1 / 100 = δ`.
- **Amended formalization**:
  `acceptsPopulationBoundary`, `calibrationPopulationBoundary` (`Basic.lean`), and
  `algorithm_population_boundary_valid` (`PopulationValidity.lean`), which replace the indicators
  by `a ≠ 0` and `b ≠ 1` in accordance with the surrounding Appendix A justification.

### 2. Boundary Relaxation Required in Algorithm 1 for Theorem 3.2

- **Compiled source location (`arXiv:2609.25388v2`)**:
  Section 2 (Algorithm 1, Line 6; `sections/3-input_alg_population.tex`, lines 14–17), contrasted
  with Section 3 (Theorem 3.2; `sections/4-consistency.tex`, lines 29–53) and Appendix A (Proof of
  Theorem 3.2; `sections/proofs/proofs_4-consistency/proof_thm_consistency_prediction.tex`,
  lines 17, 34, 49, 56, and 81–84).
- **Note**:
  Theorem 3.2 is stated for the interval set $\mathcal{I}_p$ returned by Algorithm 1. In the main
  text (Section 2, Algorithm 1, Line 6), the strict Hoeffding margin
  $2\sqrt{\log(K^2/\delta)/N_{[a,b]}}$ is applied at every endpoint, including $a = 0$ and $b = 1$
  (`calibrationPopulation`). By contrast, Step 1 and Step 2 of the Appendix A proof of Theorem 3.2
  explicitly relax the margins at $0$ and $1$ via $\mathbbm{1}(a \neq 0)$ and
  $\mathbbm{1}(b \neq 1)$ (`calibrationPopulationBoundary`). Without that boundary relaxation, a
  constant zero-outcome model (`X ~ Unif([0, 1])`, `Y ≡ 0`, `p(x) = x`, `p*(x) = 0`, `λ = 1`,
  `ε = 1`, `n = 10`, `δ = δ₁ = 1/2`) satisfies all hypotheses of Theorem 3.2, yet
  `calibrationPopulation` returns `∅` and yields zero test coverage (`0 < 1 - δ`).
- **Formalized counterexamples**:
  - `Papers.arxiv_2609_25388.unrelaxed_calibrationPopulation_empty_of_zero_outcome`
    (`ConsistencyErrata.lean`): proves `calibrationPopulation K δ p x (fun _ ↦ 0) = ∅` for all
    `K ≥ 1` and `δ ∈ (0, 1)`.
  - `Papers.arxiv_2609_25388.unrelaxed_calibrationPopulation_violates_consistency`
    (`ConsistencyErrata.lean`): verifies all hypotheses of Theorem 3.2 on `X ~ Unif([0, 1])`,
    `Y ≡ 0`, `p(x) = x` and proves the coverage probability under unrelaxed `calibrationPopulation`
    is strictly less than `1 - δ`.
- **Amended formalization**:
  `Papers.arxiv_2609_25388.consistency_prediction` and
  `Papers.arxiv_2609_25388.consistency_prediction_log` (`Consistency.lean`), stated directly
  using `calibrationPopulationBoundary` (consistent with the Appendix A proof), with joint
  non-vacuity verified on `X ~ Unif([0, 1])`, `Y | X = x ~ Ber(x)` in
  `consistency_prediction_nonvacuous` (`ConsistencyErrata.lean`).

### 3. Logarithmic Factor $\log(1/\delta_1)$ vs. $\log(6/\delta_1)$ in Theorem 3.2 (Eq. (7))

- **Compiled source location (`arXiv:2609.25388v2`)**:
  Section 3 (Theorem 3.2, Eq. (7); `sections/4-consistency.tex`, lines 45–53), contrasted with
  Appendix A (Proof of Theorem 3.2;
  `sections/proofs/proofs_4-consistency/proof_thm_consistency_prediction.tex`, lines 25 and 132).
- **Note**:
  Theorem 3.2 states that Eq. (7) holds for all $\delta, \delta_1 > 0$ with width bound
  $$C(n, \varepsilon, \delta, \delta_1) = c_0 \log(1/\delta_1) \cdot \left(\left(\frac{\log(n/\delta)}{\lambda n}\right)^{1/3} + \frac{\varepsilon}{\delta_1}\right)$$
  for a universal constant `c₀`, whereas the Appendix A proof of Theorem 3.2 establishes
  $56 \log(6/\delta_1) \cdot (\epsilon_{\mathrm{stat}} + 4\varepsilon/\delta_1)$. For $\delta_1 = 1$,
  $\log(1/\delta_1) = 0$, and for every fixed constant `c₀ : ℝ`, choosing $\delta_1 \in (0, 1)$
  sufficiently close to $1$ on the uniform-Bernoulli model (`X ~ Unif([0, 1])`,
  `Y | X = x ~ Ber(x)`, `p(x) = p*(x) = x`, `n = 10`, `λ = 1`, `ε = 1/100`, `δ = 1/2`) makes the
  literal Eq. (7) bound strictly smaller than `1 / 10 ≤ 1 / K`, so no grid candidate
  `[a, b] ∈ gridCandidates K` satisfies it while both $1 - \delta_1 > 0$ and $1 - \delta = 1/2 > 0$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2609_25388.eq_width_function_vanishes_at_delta_one` (`ConsistencyErrata.lean`):
    verifies that the literal Eq. (7) expression equals `0` at $\delta_1 = 1$.
  - `Papers.arxiv_2609_25388.eq_width_function_false_of_const` (`ConsistencyErrata.lean`): proves
    that for every candidate constant `c₀ : ℝ`, there exist `δ, δ₁ ∈ (0, 1]` satisfying every
    hypothesis of Theorem 3.2 where the literal Eq. (7) coverage event has probability strictly
    below `1 - δ`.
- **Amended formalization**:
  - `Papers.arxiv_2609_25388.consistency_prediction` (`Consistency.lean`) establishes the full
    theorem for all `δ, δ₁ > 0` with the Appendix A width bound `widthBoundSharp` using
    `56 * log(6 / δ₁)`.
  - `Papers.arxiv_2609_25388.consistency_prediction_log_form` and
    `Papers.arxiv_2609_25388.consistency_prediction_log` (`Consistency.lean`) establish the
    exact logarithmic form of Eq. (7) with universal constant `c₀ = 896` on the natural regime
    `δ, δ₁ ∈ (0, 1 / 2]` (where `log(6 / δ₁) ≤ 4 log(1 / δ₁)` and
    `log(3 n / δ) ≤ 3 log(n / δ)`).

### 4. Non-Strict Predecessor Compatibility in Algorithm 4 (Appendix D)

- **Compiled source location (`arXiv:2609.25388v2`)**:
  Appendix D (Algorithm 4, `\textsc{MaxCoverageIntervals}`, line 43;
  `sections/appendix/appendix_algorithm.tex`).
- **Note**:
  Line 43 of `\textsc{MaxCoverageIntervals}` defines the predecessor index for interval
  `[s_j, e_j]` as
  $$p(j) \leftarrow \max\{\, i < j : e_i \le s_j \,\},$$
  allowing touching closed intervals (`e_i = s_j`) that intersect at a single boundary point.
  While such intervals have disjoint open interiors, downstream theorems (Theorems 4.1, 4.3, 4.4,
  and 4.5) require pairwise disjoint *closed* intervals (`I_j = [a_j, b_j]` satisfying
  `IsPairwiseDisjointIcc`, so that $\sum_j \mathbb{P}(p(X) \in I_j) \le 1$). When `p(X)` places
  mass on a shared boundary point (for example `p(X) ≡ 1 / 2` on `ℐ = {(0, 1 / 2), (1 / 2, 1)}`
  with `l = 1`), the literal `e_i ≤ s_j` rule retains both touching intervals
  (`totalCoveredLength = 1`), violating `IsPairwiseDisjointIcc` and producing total prediction mass
  `m₁ + m₂ = 2 > 1` (so uncovered mass `1 - ∑_j m_j = -1 < 0`). Under the strict compatibility rule
  `e_i < s_j` needed for closed-interval disjointness, only one interval can be retained
  (`totalCoveredLength = 1 / 2`).
- **Formalized counterexample**:
  - `Papers.arxiv_2609_25388.disjointCalibrationLiteral_violates_disjointness` (`Basic.lean`):
    formalizes the literal `e_i ≤ s_j` dynamic program (`disjointCalibrationLiteral`) and proves on
    `ℐ = {(0, 1 / 2), (1 / 2, 1)}` with `l = 1` that `disjointCalibrationLiteral` violates
    `IsPairwiseDisjointIcc` (`totalCoveredLength = 1`) and yields `1 < ∑ ab, predMass ...` for
    `p ≡ 1 / 2`, whereas repaired `disjointCalibration` satisfies `IsPairwiseDisjointIcc` and
    attains `totalCoveredLength = 1 / 2`.
- **Amended formalization**:
  `Papers.arxiv_2609_25388.disjointCalibration` (`Basic.lean`), which implements the sorted
  weighted interval scheduling dynamic program (`maxCovOpt`, `maxCovBacktrack`) with strict
  compatibility `e_i < s_j`, together with `disjointCalibration_subset`,
  `disjointCalibration_length_le`, `disjointCalibration_pairwiseDisjoint`,
  `disjointCalibration_isPICPISet`, and `disjointCalibration_max_length`.

### 5. Implicit Parameter Range ($\varepsilon \le 1/4$) and Open-Interior Disjointness in Lemma 3.4

- **Compiled source location (`arXiv:2609.25388v2`)**:
  Section 3.1 (Lemma 3.4; `sections/4-consistency.tex`) and Appendix A (Proof of Lemma 3.4;
  `sections/proofs/proofs_4-consistency/proof_lem_dist-regularity.tex`).
- **Note**:
  Lemma 3.4 is stated for arbitrary $\varepsilon, \delta > 0$ and "disjoint intervals
  $[a_i, b_i] \subseteq [0, 1]$" satisfying $4\varepsilon \le |b_i - a_i| \le 56\varepsilon \log(3/\delta)$.
  Two implicit conventions from the constructive proof are made explicit in the formal statement
  `Papers.arxiv_2609_25388.exists_partition_bounded_cond_mean` (`PartitionRegularity.lean`):
  1. **Range restriction `ε ≤ 1 / 4`**: Since every interval $[a_i, b_i] \subseteq [0, 1]$ has
     length at most $1$ and the proof discretizes $[0, 1]$ into $K = \lfloor 1 / (4\varepsilon) \rfloor$
     bins of width $1/K \ge 4\varepsilon$, the lower length bound $4\varepsilon \le b_i - a_i$
     requires $\varepsilon \le 1 / 4$ (for $\varepsilon > 1 / 4$ and $\delta < 1$, no subinterval of
     $[0, 1]$ has length at least $4\varepsilon$). `exists_partition_bounded_cond_mean` therefore
     takes `hε_le : ε ≤ 1 / 4`; in Theorem 3.2 (`Consistency.lean`), the complementary large-margin
     regime ($K = 1$) is handled directly by `consistency_prediction_K_eq_one` using `[0, 1]`.
  2. **Open-interior disjointness (`Set.Ioo`)**: Merging consecutive closed grid bins
     $[(s - 1)/K, t/K]$ produces intervals that may touch at a shared grid endpoint while having
     pairwise disjoint open interiors $(a_i, b_i)$. This matches both the Appendix A construction
     and the downstream hypothesis of Lemma 3.5 ("intervals with disjoint interiors"), so
     `exists_partition_bounded_cond_mean` states disjointness as
     `(ℐ : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2`.

### 6. Explicit Feasibility Hypothesis in Theorem 4.4

- **Compiled source location (`arXiv:2609.25388v2`)**:
  Section 4.2 (Algorithm 2 and Theorem 4.4; `sections/5-conformal_classification.tex`) and
  Appendix A (Proof of Theorem 4.4; `sections/proofs/proofs_5-conformal/proof_thm_mc_optimality.tex`).
- **Note**:
  Theorem 4.4 states class-conditional coverage and expected label-set size optimality for the
  population-optimal label set $C_{\mathrm{mc}}^*(X; \alpha)$ obtained by minimizing
  $\sum_{j \in S_g} m_{g,j}$ over subsets $S_g$ satisfying $\Gamma_g(S_g) \le \alpha_g$. When the
  available PICPI collection leaves substantial uncovered prediction mass $t_g = 1 - \sum_j m_{g,j}$,
  it can happen that $\Gamma_g(S_g) > \alpha_g$ for every subset $S_g$, so the feasible family
  `certifiedFeasibleSubsets` is empty and no subset can certify target miscoverage $\alpha_g$.
- **Formalized infeasibility witness**:
  - `Papers.arxiv_2609_25388.certifiedFeasibleSubsets_empty_witness` (`Classification.lean`):
    on a single-interval class with prior $\pi_0 = 1/2$, interval $[1/4, 3/4]$ of mass $m = 1/2$
    (uncovered mass $t = 1/2$), and target level $\alpha = 1/2$, we have
    $\Gamma(\emptyset) = \min(7/4, 1) = 1 > 1/2$ and
    $\Gamma(\{0\}) = \min(1, 3/4) = 3/4 > 1/2$, so `certifiedFeasibleSubsets = ∅`.
- **Formalized statements**:
  `Papers.arxiv_2609_25388.multiclass_optimal_cond_miscoverage_le` and
  `Papers.arxiv_2609_25388.multiclass_optimal_expected_size_isLeast` (`Classification.lean`)
  explicitly assume nonemptiness `h_feas` of `certifiedFeasibleSubsets` (whereas
  `multiclass_optimal_expected_size_le` requires no separate `h_feas` because any feasible
  competitor `S` witnesses nonemptiness). Analogously, in Theorem 4.5,
  `multiclass_same_sample_optimal_coverage_valid` (`SameSampleClassification.lean`) conditions on
  nonemptiness of `empiricalCertifiedFeasibleSubsets`.

## Source & Attribution

- **Title**: *PICPIs: Prediction-Interval-Conditional Prediction Intervals*
- **Author(s)**: Xuelin Yang, Baihe Huang, Yilong Hou, Guido Imbens, Michael I. Jordan
- **Copyright**: Copyright © 2026 Xuelin Yang, Baihe Huang, Yilong Hou, Guido Imbens, Michael I. Jordan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25388 (`arXiv:2609.25388v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal theorems and supporting lemmas are proved in `namespace Papers.arxiv_2609_25388`
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and
no custom axioms.

- **Formalized mathematical content**: All definitions, algorithms, lemmas, theorems, corollaries,
  mathematical remarks, and Appendix proofs across Sections 2–4 (Definition 2.1, Algorithm 1,
  Theorem 2.2, Definition 3.1, Theorem 3.2, Lemmas 3.3–3.5, Remark 3.6, Theorem 4.1, Corollary 4.2,
  Theorem 4.3, Algorithm 2, Theorem 4.4, Theorem 4.5), Section 5.2 (Algorithm 3, empirical
  self-consistency), and Appendices A, C (evaluation metrics), and D (Algorithm 4,
  `\textsc{MaxCoverageIntervals}`), together with joint non-vacuity and source-discrepancy
  counterexamples (`ConsistencyErrata.lean`, `PopulationValidity.lean`, `Classification.lean`, and
  `Basic.lean`).
- **Source discrepancies and clarifications noted upfront**: Two finite-sample claims in
  Theorem 3.2 require the Appendix A boundary relaxation (`calibrationPopulationBoundary`) or the
  Appendix A logarithmic width bound (`widthBoundSharp`, yielding the `896 * log(1 / δ₁)` rate for
  `δ, δ₁ ∈ (0, 1 / 2]`); an Appendix A display formula in the proof of Theorem 2.2 prints inverted
  boundary indicators; Algorithm 4 in Appendix D writes non-strict predecessor compatibility
  `e_i ≤ s_j`, whereas strict closed-interval disjointness `e_i < s_j` (`disjointCalibration`) is
  required by downstream partition-based guarantees (Theorems 4.1, 4.3, 4.4, and 4.5); Lemma 3.4
  implicitly requires `ε ≤ 1 / 4` and open-interior disjointness (`Set.Ioo`); and Theorem 4.4
  implicitly requires feasibility (`h_feas`). We formalize the sorted weighted interval scheduling
  DP and backtracking under both `e_i < s_j` (`disjointCalibration`) and literal `e_i ≤ s_j`
  (`disjointCalibrationLiteral`); see `## Formalization Notes` for exact compiled locations,
  compiling counterexamples, and repairs.
- **Empirical and narrative sections**: Experimental results, baseline descriptions, and
  simulation setups in Sections 5.1 and 5.3–5.4, Section 6 (`Related Work`), Section 7
  (`Conclusions`), and Appendices B and C (experimental setups) are empirical/narrative prose
  outside the scope of mathematical proof.

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2609_25388.*`) |
|:--- |:--- |:--- |
| Sec. 2 (Definition 2.1), Sec. 3 (Remark 3.6) | [`Basic.lean`](Papers/arxiv_2609_25388/Basic.lean) | `predMass`, `condOutcomeProb`, `condOutcomeMean`, `IsPICPI`, `IsPICPIFamily`, `IsPICPISet`, `IsRegressionPICPI`, `isRegressionPICPI_iff_isPICPI`, `isRegressionPICPI_affine_iff` |
| Sec. 2, Algorithm 1 | [`Basic.lean`](Papers/arxiv_2609_25388/Basic.lean) | `gridCandidates`, `empiricalCount`, `empiricalLabelMean`, `hoeffdingMargin`, `calibrationPopulation`, `calibrationPopulationBoundary`, `inferencePopulation` |
| Sec. 2, Theorem 2.2 (App. A proof) | [`PopulationValidity.lean`](Papers/arxiv_2609_25388/PopulationValidity.lean) | `sampleSliceEvent`, `measureReal_count_ge_and_abs_sub_condOutcomeMean_ge_le`, `measureReal_count_pos_and_abs_sub_condOutcomeProb_gt_le`, `algorithm_population_valid`, `algorithm_population_boundary_valid`, `eq21_literal_violates_population_validity` |
| Sec. 3 (Definition 3.1); Sec. 3.1, Lemmas 3.3 and 3.5 | [`LambdaRegularity.lean`](Papers/arxiv_2609_25388/LambdaRegularity.lean) | `IsLambdaRegular`, `isLambdaRegular_id_restrict_Icc`, `sample_size_interval`, `sample_size_interval_pred`, `sum_indicator_Icc_le_two_of_pairwiseDisjoint_Ioo`, `exists_subcollection_cond_dist_shift` |
| Sec. 3.1, Lemma 3.4 (App. A proof) | [`PartitionRegularity.lean`](Papers/arxiv_2609_25388/PartitionRegularity.lean) | `exists_partition_bounded_cond_mean` |
| Sec. 3, Theorem 3.2 (Eq. (7)) | [`Consistency.lean`](Papers/arxiv_2609_25388/Consistency.lean) | `statMargin`, `consistencyEpsilon`, `consistencyGridSize`, `widthBoundSharp`, `consistency_prediction`, `consistency_prediction_log_form`, `consistency_prediction_log` |
| Sec. 3 non-vacuity & source discrepancy witnesses | [`ConsistencyErrata.lean`](Papers/arxiv_2609_25388/ConsistencyErrata.lean) | `consistency_prediction_nonvacuous`, `unrelaxed_calibrationPopulation_empty_of_zero_outcome`, `unrelaxed_calibrationPopulation_violates_consistency`, `eq_width_function_vanishes_at_delta_one`, `eq_width_function_false_of_const` |
| Sec. 4.1, Theorem 4.1, Corollary 4.2; App. C (evaluation metrics) | [`ProbabilityPrediction.lean`](Papers/arxiv_2609_25388/ProbabilityPrediction.lean) | `lookupInterval`, `expandInterval`, `trueProbPredSet`, `marginal_coverage_true_prob`, `marginal_coverage_true_prob_of_condExp`, `marginal_coverage_true_prob_of_uniform_approx`, `marginal_coverage_true_prob_of_lipschitz`, `eceMid`, `ecePred`, `abs_eceMid_sub_ecePred_le`, `empiricalClassCondError` |
| Sec. 4.2, Theorem 4.3, Algorithm 2, Theorem 4.4 | [`Classification.lean`](Papers/arxiv_2609_25388/Classification.lean) | `multiclassPredSet`, `thresholdSelection`, `gammaCert`, `multiclass_cond_miscoverage_le_gamma`, `multiclass_gamma_exact_worst_case`, `multiclass_cond_miscoverage_attained`, `optimalClassSubset`, `optimalMulticlassPredSet`, `multiclass_optimal_cond_miscoverage_le`, `multiclass_optimal_expected_size_le`, `multiclass_optimal_expected_size_isLeast`, `certifiedFeasibleSubsets_empty_witness` |
| Sec. 4.2, Theorem 4.5 (App. A proof) | [`SameSampleClassification.lean`](Papers/arxiv_2609_25388/SameSampleClassification.lean) | `empiricalGammaCert`, `gammaCert_le_empiricalGammaCert`, `empiricalOptimalMulticlassPredSet`, `multiclass_same_sample_certificate_valid`, `multiclass_same_sample_optimal_coverage_valid`, `multiclass_same_sample_algorithm_valid` |
| Sec. 5.2, Algorithm 3; App. D, Algorithm 4 | [`Basic.lean`](Papers/arxiv_2609_25388/Basic.lean) | `IsEmpiricalPICPI`, `IsEmpiricalPICPISet`, `empiricalGridCalibration`, `empiricalGridCalibration_partition`, `empiricalGridCalibration_isEmpiricalPICPI`, `empiricalGridInference_spec`, `disjointCalibration`, `disjointCalibration_isPICPISet`, `disjointCalibration_pairwiseDisjoint`, `disjointCalibration_max_length`, `disjointCalibrationLiteral`, `disjointCalibrationLiteral_violates_disjointness` |
| Umbrella module (exports all 9 submodules) | [`../arxiv_2609_25388.lean`](Papers/arxiv_2609_25388/) | `Papers.arxiv_2609_25388.*` |
