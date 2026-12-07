# Partial Elastic Shape Registration of 3D Surfaces using Dynamic Programming

Lean 4 formalization (under standard Lean axioms) of Javier Bernal and Jim Lawrence, *Partial
Elastic Shape Registration of 3D Surfaces using Dynamic Programming* (`arXiv:2409.16462v1`).

## Formalization Notes

The notes below record verified mathematical statement discrepancies encountered while formalizing
Javier Bernal and Jim Lawrence, *Partial Elastic Shape Registration of 3D Surfaces using Dynamic
Programming* (`arXiv:2409.16462v1`, `paper_shape_3d_surf.tex`).

### 1. Area-Normalization Scaling Factor for Discretized Surfaces (Section 8, lines 881–884)

- **Source location**: `arXiv:2409.16462v1`, Section 8 (*Results from Implementation of
  Methods*), `paper_shape_3d_surf.tex`, lines 881–884.
- **Source statement**: After approximating the surface area $A$ as the sum of the areas of the
  triangles formed by adjacent grid points (lines 877–880), the text states:
  > "The program then proceeds to scale the discretizations of the parametrizations of the two
  > surfaces so that each surface has approximate area equal to $1$ (given a surface and its
  > approximate area, each point in the discretization of the parametrization of the surface is
  > divided by the square root of half the approximate area of the surface)."
- **Note**: In $\mathbb{R}^3$, scaling every vertex of a triangulated surface mesh by a
  positive factor $\lambda > 0$ multiplies the area of each triangle—and therefore the total mesh
  area $A$—by $\lambda^2$. Taking $\lambda = 1 / \sqrt{A / 2}$ scales the approximate surface area
  from $A > 0$ to
  $$
    \frac{1}{A / 2} \cdot A = 2 \neq 1,
  $$
  rather than $1$. (This likely reflects a factor of $2$ between the true triangle area
  $\frac{1}{2}\|(\mathbf{b} - \mathbf{a}) \times (\mathbf{c} - \mathbf{a})\|$ and the unhalved
  cross-product norm $\|(\mathbf{b} - \mathbf{a}) \times (\mathbf{c} - \mathbf{a})\|$.)
- **Formal counterexample**: In `Papers/arxiv_2409_16462/Examples.lean`:
  - `Papers.arxiv_2409_16462.meshSurfaceArea_div_sqrt_half_eq_two` proves that for *every*
    triangulated grid `pts` with positive approximate area
    $A = \mathrm{meshSurfaceArea}(\mathrm{pts}) > 0$, dividing every point by $\sqrt{A / 2}$
    produces a mesh of approximate area $2$.
  - `Papers.arxiv_2409_16462.meshSurfaceArea_unitSquareMesh` and
    `Papers.arxiv_2409_16462.meshSurfaceArea_unitSquareMesh_div_sqrt_half` exhibit an explicit
    concrete counterexample on the $2 \times 2$ unit-square grid `unitSquareMesh` with
    $\mathrm{meshSurfaceArea}(\mathrm{unitSquareMesh}) = 1$, for which dividing every point by
    $\sqrt{1 / 2}$ yields approximate area $2 \neq 1$.
- **Formalized statement**: Dividing every point in the discretization by $\sqrt{A}$ (the square root
  of the approximate area itself) normalizes the approximate area to $1$, proved in
  `Papers.arxiv_2409_16462.meshSurfaceArea_normalize_correct`.

*(Note: A minor index-bound swap appears in Section 6, line 706, where `$i=1,\ldots,N$,
$j=1,\ldots,M$` is written immediately after summing over `$j=1,\ldots,N$` and `$i=1,\ldots,M$` in
line 703; the formalization uses the consistent bounds from lines 663–703.)*

## Source & Attribution

- **Title**: Partial Elastic Shape Registration of 3D Surfaces using Dynamic Programming
- **Author(s)**: Javier Bernal, Jim Lawrence
- **Copyright**: Copyright © 2024 Javier Bernal and Jim Lawrence (retained under the Creative
  Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2409.16462v1](https://arxiv.org/abs/2409.16462v1)
  (`arXiv:2409.16462v1`; 2023 NIST Technical Note 2274, DOI
  [10.6028/NIST.TN.2274](https://doi.org/10.6028/NIST.TN.2274))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind (see
  Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2409_16462.lean`,
  `Papers/arxiv_2409_16462/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint, translating and formalizing its
  mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with
  the original authors, NIST, or George Mason University is implied.

## Mathematical Scope

All proofs in this formalization are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) — no `sorry` and no custom axioms are used.

The formalization covers all compiled mathematical definitions, theorems, lemmas, and analytical
justifications across Sections 1–8 of `arXiv:2409.16462v1`:

- **Continuous differential-geometric and topological framework (Sections 2–4)**: Theorems 1–5,
  elementary regions, regular surface parametrizations, surface area invariance under $C^1$
  reparametrizations, curve and surface square-root normal shape functions, $\mathrm{SO}(3)$
  cross-product equivariance (Section 4 Lemma), commutativity of $\mathrm{SO}(3)$ and
  reparametrizations, metric properties and group invariance of the elastic shape distance,
  Fubini iterated-integral reduction on $[0, 1]^2$, and the Section 7 rotation-transfer identity.
- **Partial registration via $\Sigma_1$ and discrete rigid alignment (Sections 5–7)**: The
  slice-preserving homeomorphism subgroup $\Sigma_1 \subseteq \Sigma_0([0, 1]^2)$, Jacobian
  reduction $\partial(u, v)/\partial(r, t) = \partial u/\partial r$, 1D slice diffeomorphisms,
  continuous upper bound over $\Sigma_1$, nonuniform composite trapezoidal quadrature weights,
  exact slicewise minimization decoupling for $E(h_j)$ and $E$, exact trace reduction for the
  rigid-alignment objective $F$, global $\mathrm{SO}(3)$ optimality of Algorithm Kabsch–Umeyama
  (`KU3`) via `PaperLib.Analysis.Matrix.SpecialOrthogonalProcrustes`, and monotone descent and
  convergence of Procedure `DP-surface-min`.
- **Benchmark surface families and mesh scaling (Section 8)**: Smoothness, injectivity, regularity,
  cyclic-permutation $\mathrm{SO}(3)$ similarity, and exact zero elastic shape distance (both full
  and $\Sigma_1$-partial) for the sine, helicoid, and cosine-sine families; bijectivity and
  derivatives of the power perturbations $(r^{5/4}, t)$ and $(r^{5/4}, t^{5/4})$; and quadratic
  triangle-mesh area scaling (including the Section 8 scaling-factor discrepancy documented in
  `## Formalization Notes`).

**Out-of-scope numerical experiments**: The empirical floating-point Matlab/Fortran runtime
measurements and numerical distance tables reported in Section 8 (computed with external
cubic-spline interpolation and the Fortran `adapt-DP` dynamic-programming routine) are software
experiments rather than mathematical theorems and are not executed or formalized here.

## Module Map

| Paper section | Lean module | Main results |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2409_16462.lean` | Public re-export of all paper modules |
| Section 2 (Theorems 1–3) | `Papers/arxiv_2409_16462/TopologyAndArea.lean` | Simple-connectivity invariance, frontier invariance (via Brouwer invariance of domain), elementary regions, normal vectors, surface area invariance |
| Sections 3–4 & 7 (Theorems 4–5, Lemma) | `Papers/arxiv_2409_16462/ShapeFunction.lean` | Curve/surface shape functions, reparametrization action, $L^2$ isometry, $\mathrm{SO}(3)$ cross-product equivariance & commutativity, elastic shape distance, Fubini & rotation-transfer identity |
| Section 5 & 8 bridge | `Papers/arxiv_2409_16462/PartialRegistration.lean` | Subgroup $\Sigma_1$, Jacobian reduction, 1D slice diffeomorphisms, upper bound on elastic shape distance, discrete slicewise decoupling, exact zero distance on benchmark surface pairs |
| Sections 6–7 (`KU3`, `DP-surface-min`) | `Papers/arxiv_2409_16462/RigidAlignment.lean` | Composite trapezoidal weights, discrete energy $F$ & matrix $A$, `KU3` global optimality on $\mathrm{SO}(3)$, rotation-swap identity, alternating-minimization descent & convergence |
| Section 8 (Examples & mesh area) | `Papers/arxiv_2409_16462/Examples.lean` | Sine, helicoid, and cosine-sine families, cyclic rotation matrix, power perturbations, triangle-mesh area scaling & scaling-factor counterexample |
| Reusable Kabsch–Umeyama theory | `PaperLib/Analysis/Matrix/SpecialOrthogonalProcrustes.lean` | General $n$-dimensional Kabsch–Umeyama $\mathrm{SO}(n)$ trace maximization and weighted Euclidean Procrustes optimality |
