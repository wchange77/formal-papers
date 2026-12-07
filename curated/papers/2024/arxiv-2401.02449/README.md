# Nonrigid Surface Registration: Gradient Calculations (`arXiv:2401.02449v1`)

Lean 4 formalization of Dániel Unyi, *Nonrigid Surface Registration: Gradient Calculations*
(`arXiv:2401.02449v1`, submitted 2024-01-03), proven under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_02449`.

## Formalization Notes

The notes below record four statement and typographical discrepancies identified while formalizing
Dániel Unyi, *Nonrigid Surface Registration: Gradient Calculations* (`arXiv:2401.02449v1`,
submitted 2024-01-03, `main.tex`). Each item is accompanied by a
repaired Lean definition/theorem and a compiling counterexample theorem on canonical Euclidean and
metric-projection carriers.

### 1. Tait–Bryan Euler Rotation Factor Ordering (`main.tex:77–86`)

- **Source statement**: In Section 1 (`main.tex:78–81`), the incremental rotation matrix is
  written as the product
  $$\tilde{\mathbf{R}} = \mathbf{R}_z(\alpha)\mathbf{R}_y(\beta)\mathbf{R}_x(\gamma),$$
  and lines 82–86 approximate $\tilde{\mathbf{R}} \approx \mathbf{I} + \tilde{\mathbf{r}}\times$
  with $\tilde{\mathbf{r}} = [\alpha,\ \beta,\ \gamma]^\top$, placing $\alpha$ in the $x$-axis
  skew-symmetric slots, $\beta$ in the $y$-axis slots, and $\gamma$ in the $z$-axis slots. (Line
  77 also writes $\sin(\cdot) \approx 0$ while retaining the first-order angle terms in the
  expansion.)
- **Note**: The Fréchet derivative of $(\alpha,\beta,\gamma) \mapsto
  \mathbf{R}_z(\alpha)\mathbf{R}_y(\beta)\mathbf{R}_x(\gamma)$ (`eulerZYX`) at $(0,0,0)$ in
  direction $(d\alpha, d\beta, d\gamma)$ is $[d\gamma,\ d\beta,\ d\alpha]^\top\times$ rather
  than $[d\alpha,\ d\beta,\ d\gamma]^\top\times$. The first-order expansion in lines 82–86
  corresponds instead to the intrinsic $X$–$Y$–$Z$ product
  $\mathbf{R}_z(\gamma)\mathbf{R}_y(\beta)\mathbf{R}_x(\alpha)$ (`eulerXYZIntrinsic`).
- **Lean formalization**:
  - `hasFDerivAt_eulerZYX_zero` and `eulerZYX_fderiv_ne_hatMatrix_witness`
    (`Papers/arxiv-2401.02449/Basic.lean`) prove the derivative of `eulerZYX` and exhibit the
    explicit direction $d\theta = [1, 0, 0]^\top$ where it differs from
    `TauCeti.crossProductMatrix ℝ ![1, 0, 0]`.
  - `hasFDerivAt_eulerXYZIntrinsic_zero` and `eulerXYZIntrinsic_sub_one_add_hatMatrix_entry_le`
    (`Papers/arxiv-2401.02449/Basic.lean`) prove the derivative of `eulerXYZIntrinsic` and the
    entrywise quadratic error bound $3(\alpha^2 + \beta^2 + \gamma^2)$ on $[-1, 1]^3$.

### 2. Closest-Point Projection Argument in the ARAP Minimization Objective (`main.tex:154` vs `171–173`)

- **Source statement**: In Section 2.1 (`main.tex:154`), the ARAP minimization problem prints the
  closest-point distance term with dynamically updated argument
  $$w_1 \sum_{i=1}^N \|\Pi_{\mathcal{Y}}(\mathbf{z}_i^{t+1}) - \mathbf{z}_i^{t+1}\|_2^2,$$
  whereas the partial derivative with respect to $\mathbf{z}_j^{t+1}$ (`main.tex:171–173`)
  differentiates the frozen previous-iterate projection
  $$w_1 \sum_{i=1}^N \|\Pi_{\mathcal{Y}}(\mathbf{z}_i^t) - \mathbf{z}_i^{t+1}\|_2^2.$$
- **Note**: On a smooth 2D target plane such as $\mathcal{Y} = \{y \in \mathbb{R}^3 \mid y_2 = 0\}$
  (`xyPlane`), $\Pi_{\mathcal{Y}}(\mathbf{z}_i^{t+1})$ moves tangentially with
  $\mathbf{z}_i^{t+1}$, so $\nabla_{\mathbf{z}_j^{t+1}} \|\Pi_{\mathcal{Y}}(\mathbf{z}_j^{t+1}) -
  \mathbf{z}_j^{t+1}\|_2^2 = 2(\mathbf{z}_j^{t+1} - \Pi_{\mathcal{Y}}(\mathbf{z}_j^{t+1}))$ has
  zero tangential component along $\mathcal{Y}$, whereas differentiating the frozen-iterate term
  yields $2(\mathbf{z}_j^{t+1} - \Pi_{\mathcal{Y}}(\mathbf{z}_j^t))$, which penalizes tangential
  displacement from $\Pi_{\mathcal{Y}}(\mathbf{z}_j^t)$.
- **Lean formalization**:
  - `arapLinearizedObjective` (`Papers/arxiv-2401.02449/ArapGradients.lean`) formalizes the
    frozen-projection objective matching `main.tex:171–173`, while
    `arapPaperObjectiveWithUpdatedClosest` formalizes the literal expression from `main.tex:154`
    using `Metric.nearestPointProj Y`.
  - `arapPaperObjectiveWithUpdatedClosest_gradient_counterexample`
    (`Papers/arxiv-2401.02449/ArapGradients.lean`) constructs the closed convex plane
    `Y = xyPlane` with `w₁ = w₂ = w₃ = 1`, a non-collinear 4-vertex tetrahedron mesh on
    `⊤ : SimpleGraph (Fin 4)`, `z_prev = 0` (`p i = Metric.nearestPointProj Y (z_prev i) = 0`),
    and `z 0 = (1, 0, 1)`, proving that the two exact gradients at `z 0` disagree.

### 3. Sign of the Local-Rotation Diagonal Block $\mathbf{A}_{r_i r_j}$ (`main.tex:202–207`)

- **Source statement**: In the block matrix assembly for ARAP registration (`main.tex:202–207`),
  the diagonal local-rotation block is written with a leading minus sign:
  $$\mathbf{A}_{r_i r_j} = -\mathrm{diag}\!\left(\sum_{k=1}^N \mathbf{L}_{1k}(\mathbf{X}_1^t - \mathbf{X}_k^t)^2,\ \dots,\ \sum_{k=1}^N \mathbf{L}_{Nk}(\mathbf{X}_N^t - \mathbf{X}_k^t)^2\right).$$
- **Note**: Because the graph Laplacian satisfies $\mathbf{L}_{jk} = -1$ for
  $k \in \mathcal{N}(j)$ and $\mathbf{X}_j^t - \mathbf{X}_j^t = \mathbf{0}$, the row sum obeys
  $$\sum_{k=1}^N \mathbf{L}_{jk}(\mathbf{X}_j^t - \mathbf{X}_k^t)^2 = -\sum_{k \in \mathcal{N}(j)} (\mathbf{X}_k^t - \mathbf{X}_j^t)^2 \succeq \mathbf{0},$$
  which already matches the normal equation derived in `main.tex:169` without an extra minus sign.
  Including the leading minus sign negates the diagonal block into a negative semidefinite matrix
  and breaks the equivalence with the stationarity equation.
- **Lean formalization**:
  - `arapArlocPaper` and `arapMatrixPaper` (`Papers/arxiv-2401.02449/ArapGradients.lean`,
    `Papers/arxiv-2401.02449/ArapRegistration.lean`) formalize the literal matrix from
    `main.tex:202–207`, and `arapArlocRepaired` / `arapMatrixRepaired` formalize the
    sign-consistent block.
  - `arapArlocPaper_counterexample` (`Papers/arxiv-2401.02449/ArapRegistration.lean`) exhibits a
    non-collinear 4-vertex 3D tetrahedron on `⊤ : SimpleGraph (Fin 4)` and the compact 2-sphere
    `Y = Metric.sphere 0 3` with `w₁ = w₂ = w₃ = 1` and closest points
    `p i = Metric.nearestPointProj Y (z_prev i)` whose global minimizer `(r, 0, rloc, z)` solves
    `arapMatrixRepaired *ᵥ u = b` while `arapMatrixPaper *ᵥ u ≠ b`.

### 4. Index Label, Operator Notation, and Stray Square Exponent in the Point-to-Plane Gradient (`main.tex:238–239`)

- **Source statement**: Section 3 (`main.tex:237–239`) introduces the point-to-plane error term
  $$w_4 \bigl(\mathbf{n}_i^\top (\Pi_{\mathcal{Y}}(\mathbf{z}_i^t) - \mathbf{z}_i^{t+1})\bigr)^2$$
  and prints its gradient with respect to $\mathbf{z}_j^{t+1}$ as
  $$2 w_4 (\mathbf{n}_i \circ \mathbf{n}_i)(\mathbf{z}_i^{t+1} - \Pi_{\mathcal{Y}}(\mathbf{z}_i^t))^2.$$
- **Note**: Differentiating a single $i$-th summand with respect to $\mathbf{z}_j^{t+1}$
  vanishes when $i \neq j$ (requiring a Kronecker $\delta_{ij}$ factor), and differentiating the
  summed objective over $i = 1, \dots, N$ evaluates at index $j$, involves the rank-one outer
  product $\mathbf{n}_j \otimes \mathbf{n}_j = \mathbf{n}_j \mathbf{n}_j^\top$ (rather than an
  entrywise Hadamard product $\mathbf{n}_j \circ \mathbf{n}_j$), and is linear (exponent $1$
  rather than $2$) in the residual vector $\mathbf{z}_j^{t+1} - \Pi_{\mathcal{Y}}(\mathbf{z}_j^t)$:
  $$\frac{\partial}{\partial \mathbf{z}_j^{t+1}} \sum_{i=1}^N w_4 \bigl(\mathbf{n}_i^\top (\Pi_{\mathcal{Y}}(\mathbf{z}_i^t) - \mathbf{z}_i^{t+1})\bigr)^2 = 2 w_4 (\mathbf{n}_j \otimes \mathbf{n}_j)\bigl(\mathbf{z}_j^{t+1} - \Pi_{\mathcal{Y}}(\mathbf{z}_j^t)\bigr).$$
- **Lean formalization**:
  - `hasGradientAt_pointToPlaneTerm_z` and `hasGradientAt_pointToPlaneObjective_z`
    (`Papers/arxiv-2401.02449/PointToPlane.lean`) prove the exact Fréchet gradients of both a
    single summand and the summed objective at index $j$.
  - `pointToPlane_gradient_sq_counterexample` (`Papers/arxiv-2401.02449/PointToPlane.lean`)
    constructs the tilted plane $Y = \{y \in \mathbb{R}^3 \mid 3 y_0 + 4 y_1 = 0\}$ with unit
    surface normals $\mathbf{n}_0 = \mathbf{n}_1 = (3/5, 4/5, 0)$ ($\|\mathbf{n}_i\| = 1$),
    closest points $\mathbf{p}_i = \Pi_Y(\mathbf{z}_i^t) = 0$, $\mathbf{z}_0 = (6/5, 8/5, 0)$,
    and $\mathbf{z}_1 = (9/5, 12/5, 0)$, proving that the true gradient with respect to
    $\mathbf{z}_0$ is $(12/5, 16/5, 0)$ (and $\mathbf{0}$ for the single $i = 1$ summand), whereas
    the outer-product squared-residual expression, the unindexed $i = 1$ expression, and both
    linear and squared Hadamard-product expressions all disagree with $(12/5, 16/5, 0)$.

## Source & Attribution

- **Title**: *Nonrigid Surface Registration: Gradient Calculations*
- **Author(s)**: Dániel Unyi
- **Copyright**: Copyright © 2024 Dániel Unyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02449 (`arXiv:2401.02449` / `arXiv:2401.02449v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every formalizable compiled definition, gradient derivation, normal equation, block linear system,
positive-semidefiniteness and positive-definiteness characterization, and global optimality
equivalence in `main.tex` (up to `\end{document}`) is formalized in
Lean 4 under standard Lean axioms on canonical `EuclideanSpace ℝ (Fin 3)`, `Matrix`,
`SimpleGraph.lapMatrix`, `InnerProductGeometry.cross3`, `TauCeti.crossProductMatrix`,
`Dynamics.inertiaTensor`, `Dynamics.rotMatX`/`rotMatY`/`rotMatZ`, and `Metric.nearestPointProj`
carriers:

1. **Euclidean cross products, hat matrices, gradient rules, Euler linearization, and nearest-point
   projections** (`Papers/arxiv-2401.02449/Basic.lean`):
   - Skew-symmetric hat matrix `hatMatrix`, action via `Matrix.toEuclideanLin`, scalar triple
     product cyclic identities, quadratic form `‖x × u‖²`, and equivalence with
     `Dynamics.inertiaTensor`.
   - Fréchet gradient rules (`HasGradientAt`) on real Hilbert spaces for quadratic norms,
     cross-product residuals, outer-product inner products, and finite sums.
   - Small-angle Tait–Bryan Euler rotation linearization (`eulerXYZIntrinsic` vs `eulerZYX`),
     Fréchet derivative at zero, quadratic approximation bound on `[-1, 1]³`, and nearest-point
     projection bridges (`Metric.metricProjSet`, `Metric.nearestPointProj`,
     `Metric.HasUniqueNearestPoint`, `nearestPointProj_eq_self_of_mem`, `xyPlane`,
     `nearestPointProj_xyPlane`).

2. **Rigid surface registration gradients and linear system**
   (`Papers/arxiv-2401.02449/RigidGradients.lean`,
   `Papers/arxiv-2401.02449/RigidRegistration.lean`):
   - Iterative rigid transformation composition (`rigidIterStep_comp`,
     `rigidIterStep_mem_specialOrthogonalGroup`), nonlinear and linearized rigid registration
     objectives on `Metric.nearestPointProj Y` (`rigidNonlinearObjective`,
     `rigidLinearizedObjective`), nearest-point projection optimality
     (`rigidNonlinearObjective_nearestPointProj_le`), and small-angle / frozen-projection
     equivalence (`rigidLinearizedObjective_eq_nonlinear`).
   - Exact partial gradients (`hasGradientAt_rigidLinearizedObjective_r`, `_t`, `_z`) and normal
     equations (`rigid_r_stationarity_iff`, `rigid_t_stationarity_iff`,
     `rigid_z_stationarity_iff`).
   - Assembly of the `(6 + 3 * N) × (6 + 3 * N)` symmetric block system
     (`rigidMatrix`, `rigidRhs`, `rigidMatrix_mulVec_eq_iff`), positive semidefiniteness
     (`posSemidef_rigidMatrix`), global optimality equivalence
     (`isMinOn_rigidLinearizedObjective_iff`), strict positive definiteness and unique minimizer
     existence when the source cloud contains three non-collinear points
     (`posDef_rigidMatrix_of_noncollinear`,
     `existsUnique_isMinOn_rigidLinearizedObjective_of_noncollinear`), Tikhonov rotation
     regularization (`rigidTikhonovObjective`, `posDef_rigidTikhonovMatrix`,
     `existsUnique_isMinOn_rigidTikhonovObjective`), and a concrete non-collinear triangle witness
     (`rigid_noncollinear_triangle_witness`).

3. **As-rigid-as-possible (ARAP) nonrigid registration gradients and linear system**
   (`Papers/arxiv-2401.02449/ArapGradients.lean`,
   `Papers/arxiv-2401.02449/ArapRegistration.lean`):
   - Graph-Laplacian neighbor-sum identities (`sum_lapMatrix_smul_eq`,
     `sum_lapMatrix_smul_sub_eq`, `sum_lapMatrix_smul_sq_hatMatrix`).
   - Nonlinear and linearized ARAP objectives on `Metric.nearestPointProj Y`
     (`arapNonlinearObjective`, `arapLinearizedObjective`,
     `arapPaperObjectiveWithUpdatedClosest`), exact partial gradients
     (`hasGradientAt_arapLinearizedObjective_r`, `_t`, `_rloc`, `_z`), and normal equations
     (`arap_r_stationarity_iff`, `arap_t_stationarity_iff`, `arap_rloc_stationarity_iff`,
     `arap_z_stationarity_iff`).
   - Assembly of the `(6 + 6 * N) × (6 + 6 * N)` ARAP system (`arapMatrixRepaired`,
     `arapWeightedMatrixRepaired`, `arapRhs`, `arapWeightedRhs`), symmetry and positive
     semidefiniteness (`isSymm_arapWeightedMatrixRepaired`,
     `posSemidef_arapWeightedMatrixRepaired`), global optimality equivalence
     (`isMinOn_arapLinearizedObjective_iff`), strict positive definiteness and unique minimizer
     existence under local vertex-neighborhood non-collinearity
     (`posDef_arapWeightedMatrixRepaired_of_noncollinear`,
     `existsUnique_isMinOn_arapLinearizedObjective_of_noncollinear`), and a concrete 4-vertex
     tetrahedron witness (`arap_tetrahedron_witness`).

4. **Point-to-plane error and augmented ARAP system**
   (`Papers/arxiv-2401.02449/PointToPlane.lean`):
   - Single-summand and summed point-to-plane registration objectives (`pointToPlaneTerm`,
     `pointToPlaneObjective`), exact partial gradients with respect to deformed vertex positions
     (`hasGradientAt_pointToPlaneTerm_z`, `hasGradientAt_pointToPlaneObjective_z`), and the
     augmented `(6 + 6 * N) × (6 + 6 * N)` system (`arapPointToPlaneMatrixRepaired`,
     `arapWeightedPointToPlaneMatrixRepaired`, `arapPointToPlaneRhs`,
     `arapPointToPlaneWeightedRhs`), symmetry, positive semidefiniteness, global optimality
     equivalence, strict positive definiteness and uniqueness under local non-collinearity, and a
     4-vertex tetrahedron witness (`arapPointToPlane_tetrahedron_witness`).
