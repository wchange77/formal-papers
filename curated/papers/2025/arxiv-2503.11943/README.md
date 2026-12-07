# Integrating Product Coefficients for Improved 3D LiDAR Data Classification

Lean 4 formalization of the mathematical definitions, examples, constructions, and theorems of
Patricia Medina, *"Integrating Product Coefficients for Improved 3D LiDAR Data Classification"*,
`arXiv:2503.11943v1` (2025), proved under standard Lean axioms.

## Formalization Notes

### 1. Scale-2 Coefficient Count Remark (Line 267)

- **Source location**: `IntegratingProductCoefficientsforImproved3DLiDARDataClassificationL.tex:267` (`arXiv:2503.11943v1`, Section 3 `\label{PCs}`).
- **Verbatim passage**: *"We compute product coefficients in scale 0 (only one coefficient), scale 1 (two coefficients) and scale 2 (3 coefficients.)"*
- **Mathematical discrepancy and repair**: In a complete binary tree of depth $n$, scale (level) $d < n$ has $2^d$ internal nodes and therefore $2^d$ product coefficients (`Papers.arxiv_2503_11943.card_level_nonLeaf_complete`). In particular, scale $2$ has $2^2 = 4 \neq 3$ product coefficients, whereas `3` is the cumulative total $2^0 + 2^1 = 3$ up to depth $2$ (and depth $3$ has $2^0 + 2^1 + 2^2 = 7$ coefficients in total). This aligns with the rest of the paper itself: Figure 4 (`IntegratingProductCoefficientsforImproved3DLiDARDataClassificationL.tex:352`) explicitly states *"There are $2^0, 2^1$ and $2^2$ product coefficients per level"*, and Section 3.2 Step 4 (line 343) enumerates all four scale-2 coefficients $a_{L(L(S_i))}$, $a_{R(L(S_i))}$, $a_{L(R(S_i))}$, and $a_{R(R(S_i))}$.
- **Formal Lean 4 verification**:
  - `Papers.arxiv_2503_11943.card_level_nonLeaf_complete`: proves that scale $d < n$ of `MeasureTheory.DyadicTree.complete n` contains exactly $2^d$ non-leaf nodes.
  - `Papers.arxiv_2503_11943.scale2_level_card_ne_three`: proves on `MeasureTheory.DyadicTree.complete 3` that the scale-$2$ node count is `4` and `4 ≠ 3` (under standard Lean axioms).
  - `Papers.arxiv_2503_11943.cumulative_coeffs_depth1_depth2_depth3` and `Papers.arxiv_2503_11943.card_nonLeaf_complete_three`: establish the cumulative totals $1$, $3$, and $7$ for trees of depth $1$, $2$, and $3$.

## Source & Attribution

- **Title**: *Integrating Product Coefficients for Improved 3D LiDAR Data Classification*
- **Author(s)**: Patricia Medina
- **Copyright**: Copyright © 2025 Patricia Medina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11943 (`arXiv:2503.11943v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, examples, constructions, and theorems from Section 3,
Section 3.2, and Section 3.3 Steps 1–3 of `arXiv:2503.11943v1` are formalized and proved with zero
`sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
external megatheorem axioms:

- **Reusable Shared Foundations (`PaperLib/` & `TauCeti`)**:
  - `PaperLib/MeasureTheory/Measure/DyadicTree.lean`: finite full binary trees
    `MeasureTheory.DyadicTree`, node/non-leaf/leaf index types, subtree descendant order, leaf
    partitions, and multiplicative path weights `DyadicTree.nodeWeight` and
    `DyadicTree.leafDensityFactor`.
  - `PaperLib/MeasureTheory/Measure/DyadicProductFormula.lean`: single-split product
    coefficients (`MeasureTheory.productCoeff`), Haar-like step functions (`MeasureTheory.haarLike`),
    dyadic set systems (`MeasureTheory.DyadicPartition`), full Lemma 1 (Fefferman–Kenig–Pipher /
    Ness) representation on both $B$ and the generated $\sigma$-algebra $\sigma(B)$, strict
    positivity on $(-1, 1)^{B_n}$, boundary subtree iff characterization on $[-1, 1]^{B_n}$,
    canonical unit-interval instantiation `unitIntervalDyadicPartition`, and sharpness
    counterexamples.
  - `TauCeti.Analysis.Convex.FiniteMean`, `TauCeti.Analysis.Matrix.SampleSecondMoment`,
    `PaperLib.Statistics.Whitening.PCAOptimality`, and
    `PaperLib.Statistics.Nonparametric.NearestNeighbors`: sample means, sample covariance
    matrices, sorted orthogonal eigendecompositions, Ky Fan / Schur variance-capture majorization,
    and tie-aware $k$-nearest neighbor sets and weights.
- **Section 3 (`Papers/arxiv_2503_11943/Defs.lean` & `Papers/arxiv_2503_11943/DyadicProductFormula.lean`)**:
  - **Definition 1 & Equations (1)–(3)**: Recalls of `productCoeff` (`eq1_left`, `eq2_right`,
    `eq3_quotient`, `productCoeff_zero_of_measureReal_eq_zero`), uniqueness when $\mu(S) \neq 0$
    (`productCoeff_unique`), and the uniform bound $|a_S| \le 1$ (`abs_productCoeff_le_one`,
    `productCoeff_mem_Icc`).
  - **Equation (4)**: The Haar-like step function $h_S = \mathbf{1}_{L(S)} -
    \mathbf{1}_{R(S)}$ taking $1$ on $L(S)$, $-1$ on $R(S)$, and $0$ outside $S$
    (`haarLike_eq_*`).
  - **Example 1 & Equation (5)**: Both the general measure form (`exampleScale0_general`) and
    concrete $[0, 1]$ witness (`scale0NaiveMeasure`, `exampleScale0Measure`,
    `exampleScale0_productCoeff_eq`, `exampleScale0_product_formula`, and full Borel measure
    equality `exampleScale0Measure_eq_withDensity`).
  - **Per-level counts & line 267 repair**: `card_level_nonLeaf_complete`,
    `scale2_level_card_ne_three`, and `cumulative_coeffs_depth1_depth2_depth3` formally verify and
    repair the line 267 remark (`"scale 2 (3 coefficients.)"` vs. $2^2 = 4$ scale-2 coefficients;
    see `## Formalization Notes`).
  - **Lemma 1 (`\label{lemma1}`, Dyadic Product Formula Representation)**: Nodewise, $\sigma(B)$,
    uniqueness, zero-root, strictly positive $(-1, 1)$, and boundary-constraint $[-1, 1]$
    specializations (`lemma1_part1_*`, `lemma1_part2_mem_Ioo`, `lemma1_part3_mem_Icc_iff`), plus
    non-degenerate unit-interval witnesses (`unitInterval_strictPos_witness`,
    `unitInterval_boundary_counterexample`).
- **Section 3.2 (`Papers/arxiv_2503_11943/Defs.lean` & `Papers/arxiv_2503_11943/LidarPointCloud.lean`)**:
  - 3D Euclidean point clouds (`Point3D := EuclideanSpace ℝ (Fin 3)`), min-max normalization into
    $[0, 1]^3$ (`minMaxNormalizePoint`, `minMaxNormalizeCloud`,
    `minMaxNormalizeCloud_subset_closedUnitCube3D`), and proof via $\mathrm{diam}([0, 1]^3) \le
    \sqrt{3} < 2$ that normalized clouds lie inside every radius-$2$ neighborhood ball
    (`closedUnitCube3D_subset_lidarSphere`, `minMaxNormalizeCloud_subset_lidarSphere`).
  - The $3$-level axis-sliced neighborhood sphere $S_i = \overline{B}(p, r)$ (radius $r = 2$,
    `lidarSphereRadius`) sliced along $x$, $y$, and $z$ (`lidarNodeSet`, `lidarDyadicPartition`)
    with normalized 3D Lebesgue measure `lidarBallNaiveMeasure` proved via orthogonal reflection
    isometries and hyperplane null-sets; explicit counting-measure formulas for all $7 = 2^0 + 2^1
    + 2^2$ product coefficients (`computeLidarSevenCoeffs`, `computeLidarSevenCoeffs_a*_eq`,
    `lidar_seven_coeffs_mem_Icc`), the $10$-dimensional augmented feature vector
    (`lidarAugmentedFeatureVec`), Lemma 1 specialization on octants and $\sigma(B)$
    (`lidar_octant_counts_product_formula`, `lidar_sigmaAlgebra_product_formula_of_subset`), and a
    non-degenerate 3D point-cloud witness (`exists_nontrivial_lidar_pointCloud_witness`).
  - Half-open axis slices (`axisLeftHalf`, `axisRightHalf`) adopt the standard convention
    $q_c < p_c$ versus $p_c \le q_c$ so boundary points such as the center $p_i$ have a unique
    branch.
- **Section 3.3 Steps 1–3 (`Papers/arxiv_2503_11943/LidarPCA.lean`)**:
  - Four LiDAR class labels (`LidarClass`), assembly and columnwise $[0, 1]^{10}$ min-max
    normalization of the $N \times 10$ feature matrix (`lidarRawFeatureMatrix`,
    `minMaxNormalizeFeatureMatrix`, `lidarNormalizedFeatureMatrix`,
    `lidarNormalizedFeatureMatrix_mem_unitCube10`).
  - Empirical row centering (`centerMatrixRows`) and sample covariance (`sampleCovOfRows`), sorted
    orthogonal eigendecomposition (`exists_isSortedEigenDecomp_sampleCovOfRows`), truncated loading
    matrices $M \in \mathbb{R}^{10 \times n}$ and projections $Z = X M$ (`pcaLoadingMatrix`,
    `pcaTransform`) for the $8$ setups $n \in \{3, \dots, 10\}$ (`eight_pca_experimental_setups`).
  - Covariance diagonalization (`sampleCovOfRows_pcaTransform`, `pcaTransform_uncorrelated`), Ky Fan
    variance-capture optimality (`pcaCapturedVariance_optimal`), monotonicity in $n$
    (`pcaCapturedVariance_mono_of_posSemidef`), full trace recovery at $n = 10$
    (`trace_sampleCovOfRows_pcaTransform_ten`), $k = 10$ nearest-neighbor classification on $Z$
    (`lidarKnnNeighborsTen`, `lidarKnnWeights`, `lidarKnnClassVote`), and non-degenerate witnesses
    (`exists_nontrivial_lidarNormalizedFeatureMatrix_witness`,
    `exists_strictly_decreasing_ten_feature_pca_witness`).

Sections 1, 2, 3.1, and 4, together with the empirical cross-validated $F_1$-score tables
(Tables 1–2) and Random Forest experimental commentary on the external 277,572-point LAS dataset,
are narrative/empirical material containing no additional mathematical theorems.

## Section-to-Module Mapping

| Source Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General dyadic tree infrastructure | `PaperLib/MeasureTheory/Measure/DyadicTree.lean` | `MeasureTheory.DyadicTree`, `complete`, `Node`, `NonLeaf`, `Leaf`, `nodeWeight`, `leafDensityFactor`, `nodeWeight_eq_zero_iff` |
| Section 3 general theory | `PaperLib/MeasureTheory/Measure/DyadicProductFormula.lean` | `MeasureTheory.productCoeff`, `haarLike`, `DyadicPartition`, `dyadic_product_formula_representation`, `dyadic_product_formula_eqOn_generateFrom`, `dyadic_product_formula_of_mem_Ioo`, `dyadic_product_formula_of_mem_Icc_iff`, `unitIntervalDyadicPartition` |
| Section 3.2 carriers & Figure 4 tree | `Papers/arxiv_2503_11943/Defs.lean` | `Point3D`, `closedUnitCube3D`, `lidarSphereRadius`, `pointCloudCountingMeasure`, `card_nonLeaf_complete_three`, `card_leaf_complete_three`, `lidarNode*`, `LidarSevenCoeffs` |
| Section 3: Def. 1, Eqs. (1)–(5), Ex. 1, Line 267, Lemma 1 | `Papers/arxiv_2503_11943/DyadicProductFormula.lean` | `eq1_left`, `eq2_right`, `eq3_quotient`, `exampleScale0_general`, `exampleScale0Measure`, `exampleScale0_productCoeff_eq`, `exampleScale0_product_formula`, `exampleScale0Measure_eq_withDensity`, `scale2_level_card_ne_three`, `lemma1_part1_*`, `lemma1_part2_mem_Ioo`, `lemma1_part3_mem_Icc_iff` |
| Section 3.2: normalization, sphere slices & 7 PCs | `Papers/arxiv_2503_11943/LidarPointCloud.lean` | `minMaxNormalizePoint`, `minMaxNormalizeCloud`, `closedUnitCube3D_subset_lidarSphere`, `lidarBallNaiveMeasure`, `lidarDyadicPartition`, `computeLidarSevenCoeffs`, `lidarAugmentedFeatureVec`, `lidar_seven_coeffs_mem_Icc`, `lidar_octant_counts_product_formula`, `lidar_sigmaAlgebra_product_formula_of_subset` |
| Section 3.3: 10D normalization, PCA & $10$-NN | `Papers/arxiv_2503_11943/LidarPCA.lean` | `LidarClass`, `lidarRawFeatureMatrix`, `lidarNormalizedFeatureMatrix`, `sampleCovOfRows`, `pcaLoadingMatrix`, `pcaTransform`, `eight_pca_experimental_setups`, `sampleCovOfRows_pcaTransform`, `pcaCapturedVariance_optimal`, `pcaCapturedVariance_mono_of_posSemidef`, `trace_sampleCovOfRows_pcaTransform_ten`, `lidarKnnNeighborsTen`, `lidarKnnClassVote` |
| Umbrella Root | `Papers/arxiv_2503_11943.lean` | Re-exports `Defs`, `DyadicProductFormula`, `LidarPointCloud`, and `LidarPCA` |
