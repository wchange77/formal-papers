# Localization from Pseudoranges: Quadrics and Duality

Lean 4 formalization of Mireille Boutin and Gregor Kemper, *Localization from Pseudoranges: Quadrics and Duality* (`arXiv:2605.28436`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified in the compiled LaTeX source `GPS_duality.tex` of Mireille Boutin and Gregor Kemper, *Localization from Pseudoranges: Quadrics and Duality* (`arXiv:2605.28436`), together with compiling Lean 4 counterexamples on genuine Euclidean configurations and the sharpened statements proved in the formalization.

### 1. Omission of paraboloids of revolution from the closed-set projection summary (Remark 7.4)

- **Source location**: `GPS_duality.tex`, lines 2961–2965 (`\label{rDuality}`, `arXiv:2605.28436`).
- **Note**: The summary sentence states that the projections to $\mathbb{R}^n$ of closed subsets $M \subseteq \mathbb{R} \times \mathbb{R}^n$ (i.e., subsets satisfying $M^{**} = M$) are spheres, prolate spheroids, hyperboloids of revolution of two sheets, pairs of points, affine subspaces, single points, or empty. This list omits **paraboloids of revolution**, which arise in Theorem 4.1 whenever $e = 1$, $3 \le m \le n$, $\langle \mathbf{u}, \mathbf{v} \rangle \ne \alpha$, and $|\mathfrak{X}| > 1$.
- **Lean counterexample**: In `Papers/arxiv_2605_28436/GeneralDuality.lean`, take the three affinely independent satellites `exParaS` $= ((0,0,0), (5,0,0), (0,5,0))$ in $\mathbb{R}^3$ and pseudoranges `exParaT` $= (0, 3, 4)$. Then $M := \mathfrak{X}(\texttt{exParaS}, \texttt{exParaT})$ is closed (`M^{**} = M`), nontrivial, and has eccentricity $e = 1$ with $\langle \mathbf{u}, \mathbf{v} \rangle \ne \alpha$. The theorem `exPara_proj_eq_paraboloidRev` proves that its spatial projection $\mathrm{pr}_2(M)$ is a paraboloid of revolution (a parabola in a 2D plane), and `exPara_not_in_remark74_list` proves that this projection does not belong to any of the seven classes listed in Remark 7.4 (as a non-degenerate paraboloid of revolution is unbounded and lacks central symmetry).
- **Sharpened statement**: `proj_gpsDual_classification` in `Papers/arxiv_2605_28436/GeneralDuality.lean` proves the complete eight-class classification for the spatial projection of every closed subset $M \subseteq \mathbb{R} \times \mathbb{R}^n$, including paraboloids of revolution alongside the seven classes listed in the text.

### 2. Floor-plane tangency uniqueness case for the indoor vacuum robot (Section 8.1)

- **Source location**: `GPS_duality.tex`, lines 3007–3008 (`\label{sec:vacuum_robot}`, `arXiv:2605.28436`).
- **Note**: In the non-centered indoor vacuum robot scenario ($m = 3$ non-collinear emitters on the ceiling plane $z = h$ and a robot on the floor plane $z = 0$), the prose states that intersecting the solution ellipse ($e > 1$, so $Q_{\mathrm{sat}}$ is a hyperbola) with the floor plane always yields two solutions and concludes that ground localization is unique in all cases except when $Q_{\mathrm{sat}}$ is a hyperbola. However, the solution ellipse lies in a vertical plane and is centered on the ceiling plane $z = h$ with vertical semi-axis $\sqrt{\rho}$ along $\mathbf{e}_3$; thus the intersection with the floor plane $z = 0$ has $2$ points when $h^2 < \rho$, **$1$ point** when $h^2 = \rho$ (the floor plane is tangent to the ellipse at a co-vertex), and $0$ points when $h^2 > \rho$. In the tangency case $h^2 = \rho$, ground localization is unique even though $Q_{\mathrm{sat}}$ is a hyperbola.
- **Lean counterexample**: In `Papers/arxiv_2605_28436/Applications.lean`, take the ceiling height $h = 9$, the three affinely independent emitters `exTangentS` $= ((12,0,9), (20,12,9), (20,-12,9))$ on `ceilingPlane 9`, and the exact zero-bias pseudoranges `exTangentT` $= (15, 25, 25)$ emitted from the true robot position $(0,0,0) \in \texttt{floorPlane}$. The theorem `exTangent_unique_ground_with_hyperbola_sat` verifies that $e = 5/4 > 1$ (so $Q_{\mathrm{sat}}$ is a hyperbola), $h^2 = 81 = \rho$, and both `solQuadric exTangentS exTangentT ∩ floorPlane` and the unsquared ground solution set `Prod.snd '' gpsSolSet exTangentS exTangentT ∩ floorPlane` have cardinality `1`.
- **Sharpened statement**: `vacuum_ellipse_trichotomy` in `Papers/arxiv_2605_28436/Applications.lean` proves the complete sharp trichotomy for the $e > 1$ case according to $h^2 < \rho$ (two intersection points, and when a ground solution exists, all three emitters lie on `satSheetPos` and the unsquared ground solution set has cardinality $2$), $h^2 = \rho$ (unique intersection point and unique ground localization solution), and $h^2 > \rho$ (empty intersection).

## Source & Attribution

- **Title**: *Localization from Pseudoranges: Quadrics and Duality*
- **Author(s)**: Mireille Boutin, Gregor Kemper
- **Copyright**: Copyright © 2026 Mireille Boutin, Gregor Kemper (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28436 (`arXiv:2605.28436`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, remarks, and worked examples in Sections 1–8 of `arXiv:2605.28436` are formalized in Lean 4 under standard Lean axioms inside `namespace Papers.arxiv_2605_28436`, using `EuclideanSpace ℝ (Fin n)` (`Eucl n`) as the ambient Euclidean space.

The numerical Monte Carlo simulation table and empirical error plots in Section 8.2 report Gaussian-noise grid experiments rather than mathematical theorems and are not simulated in Lean; the exact geometric perpendicularity theorems, zero-noise MSE vanishing results, and three-boat vs. two-boats-and-aircraft geometric contrast from Section 8.2 are proved in `Applications.lean`.

Two statement discrepancies identified during formalization (in Remark 7.4 and Section 8.1) are documented with compiling Lean counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Overview and Source Mapping

| Module | Source sections & labels | Main mathematical content |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Sections 1, 2a | Global positioning solution sets (`gpsSolSet`, `gpsSqSolSet`, `gpsIneqSet`), sphere intersection linearization, satellite matrices `gpsB`/`gpsA` and four-way rank equivalences, unique auxiliary parameters `(gpsV, gpsBeta, gpsU, gpsAlpha)`, and the parametric characterization of `gpsSqSolSet` and `solQuadric`. |
| `DegenerateCases.lean` | Section 2b | Affine containment of `solQuadric`, equal-pseudorange spherical case (`gpsU = 0`, including `m = n + 1` and `m = 1`), explicit two-satellite solutions (`m = 2`), and the collinear degenerate case (`g(b, 0) = 0` for all `b`). |
| `SatelliteQuadric.lean` | Section 3 | Dual satellite locus `satLocus`, residual `tildeH`, quadric candidates `satLocusQuad`/`satQuadric`/`satQuadricPrime`, row-appended splitting lemma, characterization for nontrivial solution sets, equal-pseudorange follow-up, and the singular-cone counterexample showing strict inclusion when `|X| = 1`. |
| `QuadricsOfRevolution.lean` | Geometry underlying Sections 4 and 6 | Perpendicular affine subspaces (`ArePerpAffineSubspaces`), spheres inside affine subspaces (`affineSphere`), prolate spheroids, two-sheeted hyperboloids of revolution, paraboloids of revolution, symmetry axes (`IsAxisOfSymmetry`), bifocal and focus–directrix characterizations, and curve/tangent-cone computations at vertices. |
| `QuadricNormalForms.lean` | Section 4a (`\label{sShape}`, `\label{eqG}`–`\label{eqH3}`) | Quadric parameters, transverse satellite subspace, normal-form equations for `gpsG` and `gpsH`, sign law `sgn(e² - 1) = sgn(ρ)`, and paraboloid satellite-count bounds. |
| `QuadricShape.lean` | Section 4a | Geometric invariants (semiaxes, semilatus rectum, vertices, foci, symmetry axis), full shape classification of `solQuadric` and `satQuadric`, focus–vertex duality, and perpendicular intersection at vertices. |
| `SatelliteQuadricShapes.lean` | Section 4b | Additional shapes (`oneSheetHyperboloid`, `rightCircularCone`, `rightCircularCylinder`), complete classification of `satQuadricPrime` without assuming multiple solutions, and full verification of all eight rows of the four-satellite example table. |
| `Inequalities.lean` | Section 5 | Half-space sheets (`satSheetPos`, `satSheetNeg`, `solSheetPos`, `solSheetNeg`), global positioning inequalities across `e > 1`, `e < 1`, and `e = 1`, extreme-satellite examples `m = 2` and `m = n + 1`, and joint 3D non-vacuity witnesses (`n = 3, m = 3`). |
| `DifferentRanks.lean` | Section 6 | Different-rank setting `rank A = m`, `rank B = m - 1`: unique bias `diffRankB0` and parameters `(diffRankV, diffRankBeta)`, spherical solution set, affine-subspace satellite locus, inequality criterion, and trichotomy for non-generic satellites and equal pseudoranges. |
| `GeneralDuality.lean` | Section 7 | General dual operator `gpsDual` (`M ↦ M^*`) for arbitrary subsets of `ℝ × ℝⁿ`, Galois closure identities, unified residual `genTildeH`, maximal-rank reduction, row-reordering solution procedure, finite witness cardinality bounds, complete spatial-projection classification of closed sets, and the parabolic projection witness (`exParaS`, `exParaT`). |
| `Applications.lean` | Section 8 | Indoor vacuum robot localization (ceiling circumcircle, redundant vs. off-circle fourth emitter, parabola/hyperbola/ellipse floor intersections, and the tangent-ellipse uniqueness witness `exTangentS`, `exTangentT`) and ocean raft perpendicularity and conditioning contrast (`boatsS`, `boatsPlaneS`, `oceanMse`). |

## Building and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_28436'
```
