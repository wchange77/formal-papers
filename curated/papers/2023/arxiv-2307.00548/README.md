# Robust Target Localization in 2D: A Value-at-Risk Approach

Formalization in Lean 4 of João Domingos and João Xavier, *Robust Target Localization in 2D: A Value-at-Risk Approach* (`arXiv:2307.00548v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All statements below refer to the arXiv preprint *Robust Target Localization in 2D: A Value-at-Risk Approach* (`arXiv:2307.00548v1`).

### 1. Circle parametrization requires non-negative range measurements `y_m ≥ 0`

- **Source location**: Section 3.2 (non-differentiability locus $N_m$ and its circle parametrization), Section 1 (Eq. (1)), and Section 4.
- **Note**: In Section 3.2, the non-differentiability locus $N_m = \{a_m\} \cup \{x : \|x - a_m\| = y_m\}$ is parametrized as
  $$N_m = \{a_m\} \cup \{a_m + y_m (\cos\theta, \sin\theta) : \theta \in [0, 2\pi]\}$$
  for real range measurements $y_m \in \mathbb{R}$ without explicitly stating $y_m \ge 0$. While all simulated measurements in Section 4 enforce non-negativity via absolute values, in Section 1 (Eq. (1)) measurements are introduced only as $y_m \in \mathbb{R}$. When $y_m < 0$, $\{x \in \mathbb{R}^2 : \|x - a_m\| = y_m\} = \emptyset$, whereas $\{a_m + y_m (\cos\theta, \sin\theta) : \theta \in [0, 2\pi]\}$ is a non-empty circle of radius $|y_m|$.
- **Counterexample (`Papers.arxiv_2307_00548.negative_range_circle_param_mismatch`)**: Setting $a = 0$ and $y = -1$ in `Papers/arxiv_2307_00548/TruncatedMajorizer.lean` yields `{x | ‖x - a‖ = y} = ∅` while the parametrized circle image is nonempty (containing `(-1, 0)`).
- **Amended statement (`Papers.arxiv_2307_00548.nonDiffSphere_eq_circleParam`)**: Adding the explicit hypothesis `0 ≤ y` restores exact equality in `Papers/arxiv_2307_00548/RangeAtomGeometry.lean`.

### 2. Hyperbolic parametrization and truncation bound `Û` require distinct anchors `a_{m₁} ≠ a_{m₂}` (`c > 0`)

- **Source location**: Section 3.2 (Lemma 2 and Lemma 3) and Section 3.3 (Lemma 5 and Algorithm 1).
- **Note**:
  1. Lemma 2 defines $\theta^* := \mathrm{arctan2}(a_{m_2} - \overline{a})$, which is applied to the nonzero vector $a_{m_2} - \overline{a} = \frac{1}{2}(a_{m_2} - a_{m_1}) \ne 0$, implicitly requiring $a_{m_1} \ne a_{m_2}$ ($c > 0$).
  2. When $a_{m_1} = a_{m_2}$ ($c = 0$) and $y_{m_1} = y_{m_2}$ ($k_H = 0$), the equal-atom locus $E_{m_1, m_2} = \mathbb{R}^2$ and the pins-and-string hyperbola $\mathcal{H}_+(0, 0) = \mathbb{R}^2$ are the entire plane (unbounded), whereas the parametric half-hyperbola curve in Lemma 3 collapses to the singleton $\{(0, 0)\}$ and the denominator $c^2$ in the truncation upper bound $\hat{U}$ of Lemma 5 vanishes. In Algorithm 1 (RPTE), non-negativity `0 ≤ y_m` is additionally needed for the discrete grid circles `coe_rpteDiscreteMajorizer_subset` (as in Section 3.2) and for $\hat{U} \ge 1$ via $k_H \le B(\hat{x})$.
- **Counterexample (`Papers.arxiv_2307_00548.coincident_anchor_hyperbola_counterexample`)**: Taking $a_1 = a_2 = 0$ and $y_1 = y_2 = 1$ in `Papers/arxiv_2307_00548/TruncatedMajorizer.lean` proves `pairSemiFocus a₁ a₂ = 0`, `equalAtomSet a₁ a₂ y₁ y₂ = Set.univ`, `focalHyperbolaPos 0 0 = Set.univ`, and `Set.range (focalHyperbolaPosParam 0 0) = {0}`.
- **Amended statements (`Papers.arxiv_2307_00548.rpteMinimizers_subset_truncatedRangeMajorizer`, `Papers.arxiv_2307_00548.coe_rpteDiscreteMajorizer_subset`)**: `rpteMinimizers_subset_truncatedRangeMajorizer` assumes distinct anchors `Pairwise (fun i j ↦ a i ≠ a j)` (holding for arbitrary `y : Fin M → ℝ`), while `coe_rpteDiscreteMajorizer_subset` assumes both distinct anchors `Pairwise (fun i j ↦ a i ≠ a j)` and non-negative measurements `∀ m, 0 ≤ y m`, matching `focalHyperbolaPos_eq_range` (`0 < c`, `0 ≤ kH ≤ 2 * c`).

### 3. Minor typographic conventions noted during formalization

- Section 1 (outlier index set): the prose writes $\mathcal{O} = \{\pi_0, \dots, \pi_L\}$ for $L$ outliers, whereas Eq. (3) in Section 1.1 and the proof of Lemma 1 in Section 3.1 establish the intended $L$-element outlier set $\{\pi_0, \dots, \pi_{L-1}\}$ discarding the $L$ strictly largest entries before $\pi_L$, formalized as `Tuple.descendingSort z ⟨L, hL⟩`.
- Section 3.1 (proof of Theorem 1) and Section 3.2 (definition of $S_m$): the display equations write $\{x : \nexists \nabla f(x) = 0\}$ for $\Phi_2$ and $S_m = \{x : \nexists \nabla f_m(x) = 0\}$, which are typographical artifacts; the surrounding prose clearly specifies `¬ DifferentiableAt` for $N_m$ and $\Phi_2$ and `fderiv = 0` for $S_m$.
- Section 3.3 (truncated majorizer elements): the regime guards comparing against $k_H$ and $k_E$ print $2k$ in place of $2c$ (compare Lemma 2 in Section 3.2); formalized with $2c$.

## Source & Attribution

- **Title**: *Robust Target Localization in 2D: A Value-at-Risk Approach*
- **Author(s)**: João Domingos, João Xavier
- **Copyright**: Copyright © 2023 João Domingos, João Xavier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00548 (`arXiv:2307.00548v1`); arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, theorems, lemmas, and algorithms in Sections 1–3 (`arXiv:2307.00548v1`, excluding empirical simulation benchmarks in Section 4) are formalized inside `namespace Papers.arxiv_2307_00548` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical shared types are used throughout: `EuclideanSpace ℝ (Fin D)`, `Tuple.descendingSort`, `TauCeti.orderStatistic`, `TauCeti.Probability.empiricalMeasureOfFintype`, `ProbabilityTheory.valueAtRisk` / `ProbabilityTheory.rvValueAtRisk`, `EuclideanGeometry.planarRotAffine`, and `EuclideanGeometry.focalEllipse` / `focalHyperbolaPos` / `focalHyperbolaNeg` (added to `PaperLib.Geometry.Euclidean.FocalConic`).
- Formalization boundary notes:
  - Non-negativity of range measurements (`0 ≤ y_m`) is made explicit in the parametric circle representation (`nonDiffSphere_eq_circleParam`) and the discrete grid inclusion (`coe_rpteDiscreteMajorizer_subset`); `rpteMinimizers_subset_truncatedRangeMajorizer` requires only distinct anchor positions and holds for arbitrary real `y`.
  - Distinct anchor positions (`Pairwise (fun i j ↦ a i ≠ a j)`) are made explicit in `rpteMinimizers_subset_truncatedRangeMajorizer` and `coe_rpteDiscreteMajorizer_subset` so every pairwise half-hyperbola has strictly positive semi-focal distance `c > 0` (preventing division by `c^2 = 0` in `Û`).
  - Section 4 (Numerical Results) contains Monte Carlo benchmark experiments rather than mathematical theorems and is outside formalization scope.

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1–2 (Eqs. (1)–(11)) | `Papers/arxiv_2307_00548/RiskPercentile.lean` | `percentile`, `percentile_eq_rvValueAtRisk_empiricalMeasure`, `rangeDeviationLoss`, `rpteObjective`, `rpteObjective_eq_rvValueAtRisk`, `rpteMinimizers` |
| Section 3.1 (Definition 1, Theorem 1, Remark 1, Lemma 1, Example 1) | `Papers/arxiv_2307_00548/SelectorMajorization.lean` | `IsSelectionPartition`, `IsMSelector`, `BoundaryAgreement`, `selectorMajorizer`, `selector_majorization`, `not_selector_majorization_without_boundary_cond`, `percentileSelectionRule`, `percentile_boundary_agreement`, `scalarLocalizationMajorizer`, `scalar_localization_minimizer_mem` |
| Shared planar focal conic library | `PaperLib/Geometry/Euclidean/FocalConic.lean` | `EuclideanGeometry.focalEllipse`, `focalHyperbolaPos`, `focalHyperbolaNeg`, `focalEllipse_eq_image_Icc`, `focalHyperbolaPos_eq_range`, `abs_le_arcosh_of_norm_focalHyperbolaPosParam_le` |
| Section 3.2 (Definitions 2–3, Lemma 2, Lemma 3, untruncated majorization) | `Papers/arxiv_2307_00548/RangeAtomGeometry.lean` | `hasFDerivAt_rangeDeviationLoss`, `fderiv_rangeDeviationLoss_ne_zero`, `nonDiffRangeAtom_eq`, `nonDiffSphere_eq_circleParam`, `equalAtomSet_eq_rigidMotion_focalConic`, `rangeMajorizer`, `rpteMinimizers_subset_rangeMajorizer` |
| Section 3.3 (Lemma 4, Lemma 5, Algorithm 1) | `Papers/arxiv_2307_00548/TruncatedMajorizer.lean` | `rpteNormBound`, `norm_le_rpteNormBound`, `exists_isMinOn_rpteObjective`, `hyperbolaTruncRatio`, `hyperbolaTruncBound`, `truncatedRangeMajorizer`, `rpteMinimizers_subset_truncatedRangeMajorizer`, `rpteDiscreteMajorizer`, `rpteGridEstimator`, `rpte_nondegenerate_2d_witness` |
