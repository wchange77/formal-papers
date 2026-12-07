# A New Method of Finding All Roots of Simple Quaternionic Polynomials (`arXiv:1109.2503v2`)

Lean 4 formalization of Lianggui Feng and Kaiming Zhao, *A new method of finding all Roots of simple quaternionic polynomials* (`arXiv:1109.2503v2`).

## Formalization Notes

Notes on typographical discrepancies identified while formalizing Lianggui Feng and Kaiming Zhao, *A new method of finding all Roots of simple quaternionic polynomials* (`arXiv:1109.2503v2`, `main.tex`). All numbered theorems and corollaries (Theorem 1, Corollary 2, Corollary 3, Theorem 4, and Corollary 5) hold as stated.

### 1. Real roots in Section 5, Example 4 (`main.tex:1603`)

- **Source statement**: In Section 5, Example 4 (`main.tex:1597-1603`), for the equation $p(z) = z^{1000} - 2 = 0$ over $\mathbb{H}$, line 1601 correctly writes the complex solution set as
  $$\{\pm\sqrt[1000]{2}\} \cup_{k=1}^{499} \{\eta_k = \sqrt[1000]{2}\,e^{\frac{k\pi\mathbf{i}}{500}}, \bar{\eta}_k\},$$
  whereas the concluding display on line 1603 writes the quaternionic solution set as
  $$\{\pm 1\} \cup_{k=1}^{499} [\sqrt[1000]{2}\,e^{\frac{k\pi\mathbf{i}}{500}}].$$
- **Discrepancy and repair**: Evaluating $p(z) = z^{1000} - 2$ at $z = \pm 1$ gives $(\pm 1)^{1000} - 2 = -1 \neq 0$, whereas $(\pm 2^{1/1000})^{1000} - 2 = 0$. In [`Papers/arxiv_1109_2503/Examples.lean`](Papers/arxiv_1109_2503/Examples.lean), `Papers.arxiv_1109_2503.example4_one_not_root` verifies $p(1) \neq 0$ and $p(-1) \neq 0$, and `Papers.arxiv_1109_2503.example4_zeroSet` proves the corrected solution set
  $$\{\pm 2^{1/1000}\} \cup \bigcup_{k=1}^{499} [2^{1/1000}\,e^{k\pi\mathbf{i}/500}].$$

## Source & Attribution

- **Title**: *A new method of finding all Roots of simple quaternionic polynomials*
- **Author(s)**: Lianggui Feng, Kaiming Zhao
- **Copyright**: Copyright © 2011 Lianggui Feng, Kaiming Zhao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1109.2503 (`arXiv:1109.2503v2`); arXiv math.RA (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, corollaries, root-finding algorithms, worked examples, and right-hand duality results in Sections 1–6 of `arXiv:1109.2503v2` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration placed inside `namespace Papers.arxiv_1109_2503`. Empirical MATLAB execution-time remarks in Section 5 are not formalized as runtime benchmarks. One minor typographical slip in Section 5, Example 4 (`main.tex:1603`) is documented in `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_1109_2503/Defs.lean`](Papers/arxiv_1109_2503/Defs.lean) | Section 1 & Section 2 setup (Definition 1.1, Eqs. `(2.1)`–`(2.5)`) | `conjClass`, `IsSphericalZero`, `IsIsolatedZero`, `normalizeConst`, `evalMatrixPoly`, `matrixPoly`, `derivedFst`, `derivedSnd`, `discriminantPoly`, `realDiscriminantPoly`, `det_matrixPoly` |
| [`Papers/arxiv_1109_2503/RootClassification.lean`](Papers/arxiv_1109_2503/RootClassification.lean) | Section 2 main classification (Theorem 1, Eqs. `(2.4)`–`(2.13)`) | `matrixPolyQuot`, `charpoly_dvd_discriminantPoly_of_evalMatrixPoly_eq_zero`, `IsDiscriminantFactorization`, `case2SystemMatrix`, `isolatedRootFormula`, `theorem1_zeroSet_of_isDiscriminantFactorization`, `zeroSet_eq_realRoots_union_isolated_union_spherical`, `theorem1_normalized_const` |
| [`Papers/arxiv_1109_2503/CompanionAlgorithm.lean`](Papers/arxiv_1109_2503/CompanionAlgorithm.lean) | Section 3 (Algorithms 1 & 2, companion polynomial, power iteration, radicand misprint) & Section 5 identity | `companionPoly`, `companionPoly_eq_realDiscriminantPoly`, `psAlpha`, `psBeta`, `joA`, `joB`, `algorithm1_zeroSet_eq`, `joIsolatedZero`, `algorithm2_zeroSet_eq`, `joMisprintNormW_counterexample` |
| [`Papers/arxiv_1109_2503/CorollariesAndGcd.lean`](Papers/arxiv_1109_2503/CorollariesAndGcd.lean) | Section 2 Corollaries 2 & 3, Theorem 4, Corollary 5, and Section 6 right-hand duality | `exists_eval_eq_zero_of_pos_natDegree`, `finite_zeroSet_iff_sphericalZeroSet_eq_empty`, `corollary3a_zeroSet_map_algebraMap_real`, `corollary3b_zeroSet_map_ofComplex`, `corollary3c_finite_zeroSet_iff`, `reducedDiscriminant`, `reducedRootFormula`, `theorem4_zeroSet`, `ncard_conjClass_image_sphericalZeroSet_le_div_two`, `evalRight`, `zeroSetRight_eq_star_image_zeroSet`, `exists_evalRight_eq_zero_of_pos_natDegree` |
| [`Papers/arxiv_1109_2503/Examples.lean`](Papers/arxiv_1109_2503/Examples.lean) | Section 4 (Examples 1–3) & Section 5 (Example 4) | `example1_zeroSet`, `example2_zeroSet`, `example3_companionPoly`, `example3_zeroSet`, `example4_zeroSet`, `example4_one_not_root` |
