# Path Tracking using Echoes in an Unknown Environment: the Issue of Symmetries and How to Break Them

## Formalization Notes

All references below are to the compiled text of `self_location.tex`
(`arXiv:2403.00698v1`, 2024-03-01).

### 1. Theorem 9: Completeness of Algorithm 8 for Arbitrary Symmetric Matrices

- **Source location**: `self_location.tex`, Section 4, Algorithm 8, Theorem 9, and its proof.
- **Note**:
  Algorithm 8 accepts two arbitrary real symmetric matrices $A \in \mathbb{R}^{m \times m}$
  and $B \in \mathbb{R}^{n \times n}$ together with $1 \le r \le \min\{m, n\}$, and specifies as output
  indices $1 \le i_1 < \dots < i_r \le m$ and pairwise distinct $j_1, \dots, j_r \in \{1, \dots, n\}$
  satisfying $A_{i_1 \dots i_r} = B_{j_1 \dots j_r}$ and
  $\operatorname{b-rank}(A_{i_1 \dots i_r}) = r - 1$, or `FAIL` if no such indices exist.
  However, Step (3) of the algorithm tests $\operatorname{b-rank}(A_{i_1 \dots i_k}) = k - 1$ at
  every intermediate depth $1 \le k \le r$. In the completeness proof of Theorem 9, the claim
  that failure of a Step (3) condition implies
  $(i'_1, j'_1, \dots, i'_k, j'_k) \ne (i_1, j_1, \dots, i_k, j_k)$ requires the target solution
  $(i'_1, \dots, i'_r)$ to satisfy $\operatorname{b-rank}(A_{i'_1 \dots i'_k}) = k - 1$ for every
  prefix $1 \le k \le r$, which does not follow from $\operatorname{b-rank}(A_{i'_1 \dots i'_r}) = r - 1$
  for general symmetric matrices $A$.
- **Counterexample (`Papers/arxiv_2403_00698/SubmatrixMatching.lean`)**:
  For $m = n = r = 3$ and the real symmetric matrix (`nonEuclideanCounterexampleMatrix`)
  $$A = B = \begin{pmatrix} 0 & 0 & 1 \\ 0 & 0 & 2 \\ 1 & 2 & 0 \end{pmatrix},$$
  all standing and local hypotheses of Algorithm 8 and Theorem 9 hold
  (symmetric, zero diagonal, pairwise distinct strictly upper-triangular entries $0, 1, 2$, and
  $1 \le 3 \le \min\{3, 3\}$). The identity indices $(1, 2, 3), (1, 2, 3)$ satisfy the full output
  specification (`IsMatchingSubmatrix A A id id`), since the $4 \times 4$ bordered matrix of $A$
  has determinant $1 \ne 0$ and thus $\operatorname{b-rank}(A) = 2 = r - 1$. Yet at $k = 2$,
  the leading $2 \times 2$ principal submatrix $A_{1,2} = 0$ has $\operatorname{b-rank}(A_{1,2}) = 0 \ne 1$,
  so Algorithm 8 returns `FAIL`. This is verified in Lean by
  `Papers.arxiv_2403_00698.tMatch_counterexample_non_euclidean`.
- **Amended statements (`Papers/arxiv_2403_00698/SubmatrixMatching.lean`)**:
  - Termination, soundness (`matchSubmatrices_sound`), and the $\mathcal{O}(m^r n + m^2 n^2)$
    operation bound (`matchComparisons_le`, `matchRankOps_le`, `matchTotalOps_bigO`) hold
    unconditionally for all real symmetric matrices $A, B$.
  - For arbitrary symmetric matrices $A, B$, `matchSubmatrices_isSome_iff` proves that Algorithm 8
    succeeds if and only if there exists a matching tuple satisfying the
    prefix-hereditary bordered-rank condition `IsPrefixMatchingSubmatrix A B idxI idxJ`
    (i.e. $\operatorname{b-rank}(A_{i_1 \dots i_k}) = k - 1$ for every $1 \le k \le r$).
  - When $A$ is a Euclidean squared-distance matrix $A_{a,b} = \lVert \mathbf{v}_a - \mathbf{v}_b \rVert^2$
    — the exact setting in which Algorithm 6 Step (5) invokes Algorithm 8 — Proposition 4(a)
    guarantees the prefix-hereditary condition automatically
    (`isPrefixMatchingSubmatrix_iff_of_sqDistMatrix`), and
    `matchSubmatrices_correct_euclidean` proves unconditional soundness and completeness.

## Source & Attribution

- **Title**: *Path Tracking using Echoes in an Unknown Environment: the Issue of Symmetries and How to Break Them*
- **Author(s)**: Mireille Boutin, Gregor Kemper
- **Copyright**: Copyright © 2024 Mireille Boutin, Gregor Kemper (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00698 (`arXiv:2403.00698`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems,
remarks, and algorithms in `self_location.tex` (`arXiv:2403.00698v1`,
dated 2024-03-01), verified completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no extra axioms and no `sorry`s.

Every declaration lives inside `namespace Papers.arxiv_2403_00698` and is stated on canonical
Mathlib, TauCeti, and PaperLib carriers (`EuclideanSpace ℝ (Fin n)`, `AffineSubspace`,
`EuclideanGeometry.reflection`, `EuclideanGeometry.perpBisector`, `MvPolynomial (Fin n) ℝ`,
`QuadraticForm`, `QuadraticMap.associated`, `Matrix.gram`, `Matrix.rank`, `Matrix.orthogonalGroup`,
`EuclideanGeometry.planarRot`, and `Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁`).

One statement discrepancy in Theorem 9 (completeness of Algorithm 8
for arbitrary non-Euclidean symmetric matrices) is documented with a compiling Lean counterexample
and sharp repaired completeness theorems in `## Formalization Notes`.

## Section-to-Module Map

| Source section & statements | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2: Lemma 3(a)–(c), Theorem 1 (incl. distance-uniqueness inequalities), Theorem 2, bridge to Theorem 7(b) | `Papers/arxiv_2403_00698/SymmetryBreaking.lean` | `IsAffineHyperplane`, `hyperplaneRefl`, `NoThreeMeetCodimTwo`, `SourceDistanceRigidity`, `symmetries_lemma_a`, `symmetries_lemma_b`, `symmetries_lemma_c`, `symmetries_three_dim`, `symmetries_two_dim`, `symmetries_three_dim_implies_source_rigidity` |
| Section 2: Remark 1(a)–(b) (incl. planar rotation-reflection identity), regular `k`-gon counterexample, 2D/3D witnesses | `Papers/arxiv_2403_00698/SymmetryExamples.lean` | `isometry_eq_id_on_affineSpan_reflections`, `planarRot_two_mul_comp_hyperplaneRefl`, `two_dim_origin_lines_isometry_counterexample`, `regular_polygon_reflection_arrangement`, `witness_symmetries_three_dim`, `witness_symmetries_two_dim` |
| Section 3: Cayley–Menger matrix, bordered rank, Remark 2, Proposition 4(a)–(b), bordered Gram matrix, barycentric recovery, Proposition 5 | `Papers/arxiv_2403_00698/CayleyMenger.lean` | `borderMatrix`, `borderedRank`, `sqDistMatrix`, `cayleyMengerMatrix`, `innerBorderMatrix`, `distBorderMatrix`, `borderedRank_quadratic_eq`, `cayleyMenger_rank_eq`, `eq_of_dist_eq_on_affineSpan`, `barycentric_recovery_of_dist`, `sqDistMatrix_eq_transpose_mul_inv_cayleyMenger_mul`, `cayleyMengerMatrix_det_eq_simplex_cayleyMengerDet` |
| Section 4: Algorithm 8, Theorem 9, Remark 3 | `Papers/arxiv_2403_00698/SubmatrixMatching.lean` | `IsMatchingSubmatrix`, `IsPrefixMatchingSubmatrix`, `matchSubmatricesRun`, `matchSubmatrices`, `matchSubmatrices_sound`, `matchSubmatrices_isSome_iff`, `matchSubmatrices_correct_euclidean`, `tMatch_counterexample_non_euclidean`, `matchComparisons_le`, `matchRankOps_le`, `matchTotalOps_bigO`, `card_admissibleMatchPairs`, `matchTotalOps_four_le_pow_five` |
| Section 4: Cayley–Menger polynomial, point reconstruction identity, Algorithm 6, Theorem 7, combined 3D theorem, 3D witness | `Papers/arxiv_2403_00698/PathReconstruction.lean` | `rigidApply`, `cayleyMengerPoly`, `cayleyMengerPoly_eq_zero_of_point`, `homogMatrix`, `nailMatrix`, `reconstructPoint`, `nail_identity`, `pose_recovery_eq`, `detectedDistMatrix`, `locateStep`, `locateStep_correct_init`, `locateStep_correct_with_known`, `generic_loudspeaker_locateStep_correct`, `witness_locateStep_correct` |
| Umbrella export | `Papers/arxiv_2403_00698.lean` | Publicly imports all five modules above |
