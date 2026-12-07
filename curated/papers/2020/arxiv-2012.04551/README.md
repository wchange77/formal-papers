# CoShaRP: A Convex Program for Single-Shot Tomographic Shape Sensing (`arXiv:2012.04551`)

Lean 4 formalization of the mathematical definitions, geometric characterizations, proximal
operators, primal–dual optimization algorithm, and greedy image-formation guarantees of
*"CoShaRP: A Convex Program for Single-shot Tomographic Shape Sensing"* (`arXiv:2012.04551`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom
or external axioms.

## Formalization Notes

The notes below record four minor statement discrepancies encountered while formalizing the compiled
LaTeX source `main.tex` of Ajinkya Kadu, Tristan van Leeuwen, and
K. Joost Batenburg, *"CoShaRP: A Convex Program for Single-shot Tomographic Shape Sensing"*
(`arXiv:2012.04551`, DOI `https://doi.org/10.1088/1361-6420/ac1776`). Each item below is paired
with a machine-checked counterexample in `Papers/arxiv_2012_04551/Errata.lean` (`namespace
Papers.arxiv_2012_04551`) constructed on the paper's actual mathematical carriers under standard
Lean axioms.

---

### 1. Primal–Dual Step-Size Condition in Section 4.1 (`main.tex`, line 458)

- **Compiled source statement (`arXiv:2012.04551`, `main.tex:458`)**: In the Chambolle–Pock
  primal–dual splitting for $\min_z f(\boldsymbol{A}\boldsymbol{\Psi} z) + g(z)$, the step sizes
  $\gamma, \tau > 0$ are constrained by the un-squared operator-norm bound
  $$\gamma \tau \le \|\boldsymbol{A}\boldsymbol{\Psi}\|^{-1}.$$
- **Analysis and amended hypothesis**: In the Chambolle–Pock primal–dual algorithm (Chambolle and
  Pock, *J. Math. Imaging Vis.* 40 (2011), Theorem 1; cited as `\cite{Chambolle2010}` in
  `main.tex:453`), positive-definiteness and Fejér descent of the primal–dual Lyapunov energy
  require the squared operator-norm condition
  $$\gamma \tau \|\boldsymbol{A}\boldsymbol{\Psi}\|^2 < 1$$
  (which also matches the authors' own numerical parameter choice $\gamma = 1.2\sigma$,
  $\tau = 0.8\sigma$ with $\sigma = \|\boldsymbol{A}\boldsymbol{\Psi}\|^{-1}$ in `main.tex:606`,
  where $\gamma\tau \|\boldsymbol{A}\boldsymbol{\Psi}\|^2 = 0.96 < 1$). When
  $\|\boldsymbol{A}\boldsymbol{\Psi}\| > 1$, the inequality
  $\gamma\tau \le \|\boldsymbol{A}\boldsymbol{\Psi}\|^{-1}$ permits
  $\gamma\tau \|\boldsymbol{A}\boldsymbol{\Psi}\|^2 > 1$, under which the iterates can enter a
  non-convergent periodic cycle.
- **Formalized repair and counterexample**:
  - Global primal–dual convergence under $\gamma\tau \|M\|^2 < 1$ is proved in
    `Papers.arxiv_2012_04551.tendsto_cosharpPDIter` (`Papers/arxiv_2012_04551/Algorithm.lean`)
    via `Optimization.tendsto_compositeChambollePockIter`
    (`PaperLib/Optimization/PrimalDual/CompositeChambollePock.lean`).
  - `Papers.arxiv_2012_04551.erratum_stepsize_not_convergent`
    (`Papers/arxiv_2012_04551/Errata.lean`) exhibits a single-shot CoShaRP instance with $m = 1$,
    $n = 2$, $p = 2$, $K = 1$, ray matrix $\boldsymbol{A} = \begin{pmatrix} 4 & -3 \end{pmatrix}$
    satisfying column ray coverage (`HasRayCoverage`), identity two-voxel dictionary
    $\boldsymbol{\Psi} = I_2$ ($\|\boldsymbol{A}\boldsymbol{\Psi}\| = 5$), $y = (1/2)$, and step
    sizes $\gamma = 1$, $\tau = 1/5$ satisfying
    $\gamma\tau = 1/5 = \|\boldsymbol{A}\boldsymbol{\Psi}\|^{-1}$. Although $z^\star = (1/2, 1/2)$
    is the unique global solution of CoShaRP on $\Delta_2^1$, the primal–dual iterates starting from
    $z_0 = (1, 0)$, $u_0 = (1)$ alternate forever in the period-$2$ cycle
    $((1, 0), (1)) \leftrightarrow ((0, 1), (-1))$ and do not converge.

---

### 2. Sign of the Derivative in the Water-Filling Remark (`main.tex`, line 564)

- **Compiled source statement (`arXiv:2012.04551`, `main.tex:560–566`)**: For the dual root-finding
  function
  $$\phi(\mu) = \sum_{i=1}^n \min\{\max\{x_i - \mu, 0\}, 1\} - K,$$
  the remark notes that $\phi$ is non-increasing and states its derivative for Newton's method as
  $$\phi'(\mu) = |\mathcal{I}|, \qquad \mathcal{I} = \{i \in \{1,\dots,n\} : 0 \le x_i - \mu \le 1\}.$$
- **Analysis and amended formula**: Because each active summand on $0 < x_i - \mu < 1$ equals
  $x_i - \mu$ with derivative $-1$ with respect to $\mu$ (consistent with $\phi$ being
  non-increasing), the derivative at any $\mu \notin \bigcup_{i=1}^n \{x_i, x_i - 1\}$ away from the
  piecewise-linear kinks carries a minus sign:
  $$\phi'(\mu) = -|\mathcal{I}(\mu)|.$$
  (At boundary points $x_i - \mu \in \{0, 1\}$, the left and right derivatives differ by $1$.)
- **Formalized repair and counterexample**:
  - `Papers.arxiv_2012_04551.hasDerivAt_waterFillResidual`
    (`Papers/arxiv_2012_04551/Proximal.lean`) proves `HasDerivAt (waterFillResidual x K)
    (-((activeIntervalIndices x μ).card: ℝ)) μ` whenever $\mu \notin \{x_i, x_i - 1\}$ for all $i$.
  - `Papers.arxiv_2012_04551.erratum_newton_deriv_sign` (`Papers/arxiv_2012_04551/Errata.lean`)
    evaluates $n = 2$, $x = (1/2, 1/2)$, $K = 1$, and $\mu = 0$, where $|\mathcal{I}(0)| = 2$,
    $\mu \notin \{x_i, x_i - 1\}$ for every $i$, and $\phi'(0) = -2 \neq 2 = |\mathcal{I}(0)|$.

---

### 3. Termination and Cardinality Guard in Algorithm 2 (`main.tex`, line 583)

- **Compiled source statement (`arXiv:2012.04551`, , `main.tex:581–589`)**:
  Algorithm 2 initializes $\overline{x} = 0$, $i = 0$, $s = 0$ and iterates with the loop guard
  $$\text{\textbf{while} } (s \le K) \text{ or } (i \le p) \text{ \textbf{do}}$$
  indexing the sorted dictionary permutation $T(i)$ and incrementing $s \leftarrow s + 1$ whenever
   an atom is accepted, and incrementing $i \leftarrow i + 1$ each pass.
- **Analysis and repaired guard**: Two off-by-one / connective issues arise in the literal
  pseudocode guard:
  1. Disjoining `(s ≤ K) or (i ≤ p)` keeps the loop active even after $i$ has exhausted all $p$
     dictionary atoms whenever fewer than $K + 1$ atoms were accepted ($s \le K$), indexing past the
     end of the $p$-element list $T$.
  2. Using the weak inequality $s \le K$ (starting from $s = 0$ and incrementing $s \leftarrow s+1$
     on each accepted atom) allows a $(K + 1)$-th atom to be accepted when $s = K$.
  Replacing the loop condition by the $0$-indexed conjunction $(s < K) \land (i < p)$ — i.e., a
  single pass over `Fin p` accepting atoms only while $s < K$ — guarantees termination in $p$ steps
  with at most $K$ selected shapes.
- **Formalized repair and counterexample**:
  - `Papers.arxiv_2012_04551.imageFormationStep` and `Papers.arxiv_2012_04551.imageFormation`
    (`Papers/arxiv_2012_04551/Algorithm.lean`) fold over `Fin p` under the guard `st.2 < K`,
    satisfying `(imageFormation A Ψ y K z).2 ≤ K` (`imageFormation_count_le`) and exact $K$-shape
    recovery (`imageFormation_exact_recovery`).
  - `Papers.arxiv_2012_04551.erratum_alg2_while_condition`
    (`Papers/arxiv_2012_04551/Errata.lean`) demonstrates on $p = 2$, $K = 1$ with two disjoint
    unit-voxel atoms that (a) at $i = 2 = p$ and $s = 0$, the literal condition $(s \le K) \lor
    (i \le p)$ remains true past the end of `Fin 2`, and (b) replacing $s < K$ by $s \le K$ accepts
    $2 > K$ shapes, whereas `imageFormation` terminates cleanly with count $1 \le K$.

---

### 4. Polytope Regularity vs. Vertex-Transitivity of $\Delta_p^K$ (`main.tex`, line 325)

- **Compiled source statement (`arXiv:2012.04551`, `main.tex:321–325`)**: Describing the $K$-simplex
  $\Delta_p^K = \{z \in \mathbb{R}^p \mid \sum_{i=1}^p z_i = K,\; 0 \le z \le 1\}$ (the
  $(K, p)$-hypersimplex), Section 3.2 states that *"these polytopes are regular, i.e., they possess
  highest level of symmetry."*
- **Analysis and clarified statement**: Every $\Delta_p^K$ ($K \in \mathbb{N}$) is invariant under
  all coordinate permutations $\sigma \in S_p$, and $S_p$ acts transitively by linear isometries on
  its $\binom{p}{K}$ vertices (`uniform` / vertex-transitive polytopes), and for $p = 3$, $K \in
  \{1, 2\}$ the polytopes are indeed regular equilateral triangles (as shown in Figure 3). In
  dimension $p \ge 5$ with $2 \le K \le p - 2$, however, $\Delta_p^K$ is **not** a regular polytope
  (its symmetry group is not flag-transitive, and its facets are not all combinatorially
  isomorphic): the coordinate facet $\{z \in \Delta_p^K : z_1 = 0\} \cong \Delta_{p-1}^K$ has
  $\binom{p-1}{K}$ vertices, whereas $\{z \in \Delta_p^K : z_1 = 1\} \cong \Delta_{p-1}^{K-1}$ has
  $\binom{p-1}{K-1}$ vertices.
- **Formalized repair and counterexample**:
  - Vertex-transitivity of $\Delta_p^K$ for all $(p, K)$ under coordinate-permutation linear
    isometries (`exists_permLinearIsometry_eq_of_mem_extremePoints_kSimplex`) and the 3D equilateral
    triangle geometry for $p = 3$, $K \in \{1, 2\}$ (`fin3_kSimplex_geometry`) are proved in
    `Papers/arxiv_2012_04551/Model.lean` and `PaperLib/Optimization/BoxProjection/ExtremePoints.lean`.
  - `Papers.arxiv_2012_04551.erratum_ksimplex_not_regular`
    (`Papers/arxiv_2012_04551/Errata.lean`) proves that for $p = 5$, $K = 2$, the two proper
    supporting-hyperplane facets $\{z \in \Delta_5^2 : z_0 = 0\}$ (octahedral, $6$ vertices) and
    $\{z \in \Delta_5^2 : z_0 = 1\}$ (tetrahedral, $4$ vertices) have distinct extreme-point
    cardinalities ($6 \neq 4$), hence cannot be mapped to one another by any bijection or affine
    isomorphism.

## Source & Attribution

- **Title**: *CoShaRP: a convex program for single-shot tomographic shape sensing*
- **Author(s)**: Ajinkya Kadu, Tristan van Leeuwen, K Joost Batenburg
- **Copyright**: Copyright © 2021 Ajinkya Kadu, Tristan van Leeuwen, K Joost Batenburg (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04551 (`arXiv:2012.04551`); DOI:
  https://doi.org/10.1088/1361-6420/ac1776; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical definitions, theorems, remarks,
  algorithms, and geometric constructions in Sections 2, 3, and 4 of `main.tex`:
  - **Section 2 (Single-shot X-ray tomography)**: continuous cone-beam ray transform on
    $\mathbb{R}^d$, ray integrability and finite-interval truncation for continuous compactly
    supported images along nonzero rays, single-shot measurement vectors, and the column
    ray-coverage condition (`HasRayCoverage`) on the discretized tomography matrix $\boldsymbol{A}$.
  - **Section 3.1 (Roto-translation image model and shape dictionary)**: $SO(d)$ roto-translation
    operators, 2D rotation matrices, multi-copy shape superpositions, the finite roto-translation
    dictionary $\boldsymbol{\Psi}$, and exact binary coefficient representation factoring through
    $\boldsymbol{A}\boldsymbol{\Psi}$ (`exists_binary_coeff_of_contained`).
  - **Section 3.2 (CoShaRP, $K$-simplex geometry, Figures 2–3, and Remark 1)**: the $K$-simplex
    $\Delta_p^K$, the CoShaRP convex program $\min_{z \in \Delta_p^K} \|\boldsymbol{A}\boldsymbol{\Psi} z - y\|_2$,
    existence and convexity of optimal solutions, noiseless uniqueness criterion, extreme-point
    characterization ($z \in \{0,1\}^p$ with $\sum_i z_i = K$), $\binom{p}{K}$ vertex count,
    Minkowski–Carathéodory convex-hull reconstruction, $S_p$ vertex-transitivity, 3D equilateral
    triangle / singleton geometry (Figure 3), 2D binary vs. non-binary recovery geometry at
    $(0, 1)$ and $(7/20, 13/20)$ (Figure 2), and strict comparison against Sparse Shape Composition
    over the $\ell_1$-ball (Remark 1).
  - **Section 4.1 & 4.2 (Primal–dual splitting, Algorithm 1, Theorem 1, Theorem 2, and Newton
    derivative remark)**: Fenchel conjugate of $f(x) = \|x - y\|_2$, Theorem 1 closed-form dual
    proximal operator $(z - \gamma y) / \max(1, \|z - \gamma y\|_2)$, Theorem 2 unit-box
    water-filling projection onto $\Delta_p^K$ and strong Lagrangian saddle duality, exact
    derivative $\phi'(\mu) = -|\mathcal{I}(\mu)|$ of the water-filling dual residual away from
    breakpoints, unconditional Fenchel–Rockafellar qualification and composite saddle-point
    existence for CoShaRP, global primal–dual convergence of the closed-form CoShaRP Chambolle–Pock
    iterates under $\gamma\tau \|\boldsymbol{A}\boldsymbol{\Psi}\|^2 < 1$, and early-exit
    certificates for Algorithm 1.
  - **Section 4.3 (Image formation, Algorithm 2, and end-to-end recovery)**: descending-order
    coefficient sorting, non-overlapping greedy atom selection, cardinality and residual
    monotonicity invariants, pairwise disjointness of accepted nonnegative shapes, exact $K$-atom
    recovery under score separation, and an end-to-end 2D single-shot shape-recovery witness.
- **Unformalized empirical content**: Section 5 (*Numerical Experiments*, Figures 1, 4, and 5)
  reports empirical 2D simulation studies on $128 \times 128$ grids across detector counts, shape
  densities, rotation counts, non-convex templates, and Gaussian SNR levels, and contains no
  additional mathematical propositions or theorems.
- **Statement discrepancies**: Four minor statement discrepancies in `main.tex` (the un-squared
  step-size condition $\gamma\tau \le \|\boldsymbol{A}\boldsymbol{\Psi}\|^{-1}$ in Section 4.1, the
  sign of $\phi'(\mu)$ in the Section 4.2 remark, the loop guard in Algorithm 2, and facet
  non-isomorphism of $\Delta_5^2$ in Section 3.2) are documented with machine-checked
  counterexamples in `## Formalization Notes` and `Papers/arxiv_2012_04551/Errata.lean`.

## File Map

All paper-specific declarations live inside `namespace Papers.arxiv_2012_04551` and are exported
by `Papers/arxiv_2012_04551.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2012_04551/Tomography.lean` | Section 2 cone-beam transform, ray integrability, `HasRayCoverage`, Section 3.1 `rotoTranslate`, `rotMatrix2D`, `ShapeDictionary`, `exists_binary_coeff_of_contained`, and 2D tomography witness |
| `Papers/arxiv_2012_04551/Model.lean` | Section 3.2 `kSimplex`, `cosharpObj`, `IsCosharpSolution`, extreme points and symmetry, Figures 2–3 geometry, and Remark 1 comparison with Sparse Shape Composition (`IsSscSolution`) |
| `Papers/arxiv_2012_04551/Proximal.lean` | Section 4.2 `fenchelConjugate_shiftedNorm`, Theorem 1 (`proximalMap_fenchelConjugate_shiftedNorm`), Theorem 2 (`proximalMap_erealIndicator_uniformBoxSimplexSet`, `boxSimplexProj_eq_iff_lagrangian`), and `hasDerivAt_waterFillResidual` |
| `Papers/arxiv_2012_04551/Algorithm.lean` | Section 4.1 Fenchel–Rockafellar saddle existence, closed-form CoShaRP Chambolle–Pock convergence (`tendsto_cosharpPDIter`), `cosharpAlg1`, Section 4.3 `imageFormation` and `imageFormation_exact_recovery`, and `endToEnd_cosharp_2d_recovery` |
| `Papers/arxiv_2012_04551/Errata.lean` | Machine-checked counterexamples accompanying `## Formalization Notes` |
| `Papers/arxiv_2012_04551.lean` | Umbrella re-export of all `Papers.arxiv_2012_04551` modules |

Reusable paper-independent background developed in `PaperLib/`:

- `PaperLib/Optimization/BoxProjection/ExtremePoints.lean` (`BoxProjection`): extreme points,
  $k$-subset bijection, vertex count $\binom{|\iota|}{k}$, Minkowski–Carathéodory convex hull,
  coordinate-permutation vertex-transitivity, and facet vertex counts of the uniform bounded simplex
  `uniformBoxSimplexSet 0 1 k`.
- `PaperLib/Optimization/PrimalDual/CompositeChambollePock.lean` (`Optimization`): composite
  Chambolle–Pock primal–dual splitting for $\min_x g(x) + f(Kx)$ across distinct Hilbert spaces
  $K : H_1 \to_L H_2$, weak/strong zero-gap duality, Lyapunov Fejér descent under
  $\gamma\tau \|K\|^2 < 1$, finite-dimensional saddle convergence, and step-size sharpness.
