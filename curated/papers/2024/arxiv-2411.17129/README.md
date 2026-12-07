# Minimum-Distortion Continuous Cartograms by Numerically Optimized Meshes

Formalization in Lean 4 of the mathematical definitions, cost functionals, gradient derivations,
differential-geometric identities, and optimization properties in Robert C. Sargent,
*Minimum-Distortion Continuous Cartograms by Numerically Optimized Meshes* (`arXiv:2411.17129v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled LaTeX
source (`ms.tex`, `arXiv:2411.17129v1`) and the verified Lean 4
formalization.

### 1. Area Scaling Factor of Radial Projection from $T_{\mathbf{n}} S^2$ to $S^2$ (Section 6, line 555)

- **Source location**: `ms.tex`, Section 6,
  line 555 (`arXiv:2411.17129v1`).
- **Source statement**: In estimating the relative area error incurred when projecting a
  tangent-plane triangle $(\mathbf{a}^{\mathrm{tp}}, \mathbf{b}^{\mathrm{tp}},
  \mathbf{c}^{\mathrm{tp}}) \subset T_{\mathbf{n}} S^2$ radially onto the unit sphere $S^2$, the
  paper writes:
  > *"Consider an infinitesimal neighborhood of a point $\mathbf{v}^{\mathrm{tp}}$ on this triangle
  > in the tangent plane. Using similar triangles, it can be seen that the projection from the
  > plane triangle to the spherical triangle scales this neighborhood by a factor of
  > $\|\mathbf{v}^{\mathrm{tp}}\| = \sqrt{1 + \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2}$. The
  > relative area error of the projection on this neighborhood is then
  > $\sqrt{1 + \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2} - 1 \approx
  > \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2 / 2$."*
- **Note**: For any unit normal $\mathbf{n} \in S^2$ and tangent-plane point
  $\mathbf{v}^{\mathrm{tp}} = \mathbf{n} + r \mathbf{e}_1 \in T_{\mathbf{n}} S^2$ (where
  $\|\mathbf{e}_1\| = 1$ and $\mathbf{e}_1 \perp \mathbf{n}$), the radial projection map
  $\mathrm{nzd}(\mathbf{v}) = \mathbf{v} / \|\mathbf{v}\|$ contracts rather than expands distances
  since $\|\mathbf{v}^{\mathrm{tp}}\| = \sqrt{1 + r^2} \ge 1$. Specifically, its differential
  $D\,\mathrm{nzd}(\mathbf{v}^{\mathrm{tp}})$ has singular values $\|\mathbf{v}^{\mathrm{tp}}\|^{-2}$
  in the radial tangent direction $\mathbf{e}_1$ and $\|\mathbf{v}^{\mathrm{tp}}\|^{-1}$ in the
  orthogonal azimuthal tangent direction $\mathbf{e}_2$. Consequently, the exact area Jacobian
  determinant of radial projection from $T_{\mathbf{n}} S^2$ to $S^2$ is
  $$J_{\mathrm{area}}(\mathbf{v}^{\mathrm{tp}}) = \|\mathbf{v}^{\mathrm{tp}}\|^{-3} =
  \bigl(1 + \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2\bigr)^{-3/2},$$
  giving relative area distortion
  $$1 - \bigl(1 + \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2\bigr)^{-3/2} \approx
  \frac{3}{2} \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2$$
  at leading order (which still scales linearly with triangle area $\mathrm{area}(T)$ as argued in
  the subsequent sentences of line 555).
- **Lean 4 formalization & counterexample**:
  - `Papers.arxiv_2411_17129.radialProj_tangentPlane_norm` (`SphereCartogram.lean`) proves
    $\|\mathbf{v}^{\mathrm{tp}}\| = \sqrt{1 + \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2}$.
  - `Papers.arxiv_2411_17129.radialProj_tangentPlane_jacobian_det` (`SphereCartogram.lean`)
    proves the exact area Jacobian product
    $\|D\,\mathrm{nzd}(\mathbf{v}^{\mathrm{tp}})(\mathbf{e}_1)\| \cdot
    \|D\,\mathrm{nzd}(\mathbf{v}^{\mathrm{tp}})(\mathbf{e}_2)\| = (1 + r^2)^{-3/2}$.
  - `Papers.arxiv_2411_17129.radialProj_area_jacobian_ne_norm_of_ne` (`SphereCartogram.lean`)
    proves that for every $r \ne 0$, $(1 + r^2)^{-3/2} < 1 < \sqrt{1 + r^2}$ and hence
    $(1 + r^2)^{-3/2} \ne \sqrt{1 + r^2}$.

## Source & Attribution

- **Title**: *Minimum-distortion continuous cartograms by numerically optimized meshes*
- **Author(s)**: Robert C. Sargent
- **Copyright**: Copyright © 2024 Robert C. Sargent (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17129 (`arXiv:2411.17129v1`); arXiv cs.CG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2411_17129` and are re-exported by
[`Papers/arxiv_2411_17129.lean`](Papers/arxiv_2411_17129/):

- **[`Distortion.lean`](Papers/arxiv_2411_17129/Distortion.lean)** (Sections 2, 3, 4):
  - $2 \times 2$ shape distortion `shapeDistortionReal` / `shapeDistortion` and scale distortion
    `scaleDistortionReal` / `scaleDistortion` extended by $\infty$ on $\{\det A \le 0\}$.
  - Nonnegativity (`shapeDistortionReal_nonneg`, `scaleDistortionReal_nonneg`), characterization of
    zero distortion (`shapeDistortionReal_eq_zero_iff`, `scaleDistortion_eq_zero_iff`), and left
    and right $\mathrm{SO}(2)$ invariance (`shapeDistortion_mul_so2_left`,
    `shapeDistortion_mul_so2_right`, `scaleDistortion_mul_so2_left`,
    `scaleDistortion_mul_so2_right`).
  - $2 \times 2$ $\mathrm{SO}(2)$ singular value decomposition (`exists_svd_so2`,
    `exists_svd_so2_pos`), the singular-value identity `shapeDistortionReal_svd`, and strict
    convexity in each singular value (`strictConvexOn_singularValueDistortion`,
    `strictConvexOn_singularValueDistortion_left`).
  - Continuity into $[0, \infty]$ (`ℝ≥0∞`) under positive scale weighting
    (`continuous_scaleDistortion`, `continuous_shapeScaleDistortion`) alongside the
    discontinuity witness `not_continuousAt_shapeDistortion_zero` at $0$.
  - Exact Fréchet derivatives (`hasFDerivAt_det2`, `hasFDerivAt_shapeDistortionReal`,
    `hasFDerivAt_scaleDistortionReal`) and first-order invariance under skew-symmetric tangent
    frame rotations (`det2FDeriv_skew_mul`, `shapeDistortionRealFDeriv_skew_mul`,
    `scaleDistortionRealFDeriv_skew_mul`).

- **[`PlaneCartogram.lean`](Papers/arxiv_2411_17129/PlaneCartogram.lean)** (Sections 2, 3, 7):
  - Region target area normalization (`desiredArea`, `sum_desiredArea`, `desiredArea_pos`) and
    Lebesgue area-portion invariance under invertible affine triangle maps (`regionPortion`,
    `regionPortion_affine_invariant`).
  - Planar and initial triangle edge matrices (`edgeMatrix2D`, `initEdgeMatrix`), affine Jacobian
    $K = G \mathring{G}^{-1}$ (`triangleAffineMatrix`), triangle area scaling
    `transformedTriangleArea_eq_mul_det`, and invariance under $\mathrm{SO}(2)$ basis rotations
    (`initEdgeMatrix_rot`, `triangleAffineMatrix_rot`,
    `shapeDistortion_triangleAffineMatrix_rot`, `scaleDistortion_triangleAffineMatrix_rot`).
  - Intended scale `intendedScale` (`intendedScale_single_region`, `intendedScale_pos`), triangle
    weights (`landWeight`, `densityWeight`, `wShape`, `wScale`), cartographic error
    (`cartographicError`, `cartographicError_eq_zero_iff`), and continuity of extended-real plane
    cost into $[0, \infty]$ (`continuous_planeCost`).
  - Polar quadrant self-intersection barrier `boundaryBarrier` (`boundaryBarrier_ne_top_iff`,
    `continuous_boundaryBarrier`, `planeDistortionWithBoundary`) and the single-triangle
    subregion impossibility theorem (`single_triangle_subregion_impossibility`).

- **[`PlaneCartogramGrad.lean`](Papers/arxiv_2411_17129/PlaneCartogramGrad.lean)** (Section 3):
  - Exact Fréchet derivatives of triangle edge matrices (`hasFDerivAt_edgeMatrix2D`) and explicit
    coordinate derivatives (`edgeMatrix2DFDeriv_a_x` through `edgeMatrix2DFDeriv_c_y`).
  - Chain-rule derivatives of $K_T(\mathcal{V})$, transformed region areas $\mu_R$, total
    cartographic error $\mathcal{E}(\mathcal{V})$ with region/triangle sum exchange, total
    distortion $\mathcal{D}(\mathcal{V})$, total plane cost $\mathcal{C}(\mathcal{V})$
    (`hasFDerivAt_planeCostReal`), triangle stencil sparsity (`triangle_stencil_support`), and
    the real-valued boundary barrier derivative (`hasFDerivAt_boundaryBarrierReal`).

- **[`SphereCartogram.lean`](Papers/arxiv_2411_17129/SphereCartogram.lean)** (Sections 4, 6):
  - Radial normalization $\mathrm{nzd}(\mathbf{v}) = \mathbf{v} / \|\mathbf{v}\|$ (`nzd`,
    `norm_nzd`, `nzd_smul_pos`), spherical triangle midpoints (`triangleMidpoint`,
    `triangleMidpoint_eq_nzd_sum`), and tangent-plane orthogonal projection (`tangentPlaneProj`,
    `tangentPlaneProj_sub_orthogonal`, `tangentPlaneProj_normal_invariant`,
    `tangentPlaneProj_nearest`).
  - Linear independence of chordal edge vectors for distinct great-circle points on $S^2$
    (`greatCircle_collinear_not_affine_collinear`) and tangent-basis rotation covariance
    (`sphereEdgeMatrix_orth_basis`).
  - Exact Fréchet derivatives of $\mathrm{nzd}$ and $\mathbf{a}^{\mathrm{tp}}$
    (`hasFDerivAt_nzd`, `hasFDerivAt_tangentPlaneProj`), tangent-projected gradient
    `sphereProjGrad`, directional derivative along radially renormalized steps
    (`hasDerivAt_comp_nzd_step`), Armijo line-search compatibility
    (`exists_armijo_step_sphere`, `exists_satisfiesArmijo_sphere`), and failure of unprojected
    gradient steps (`unprojected_armijo_failure_example`).
  - Exact radial-projection area Jacobian scaling from $T_{\mathbf{n}}S^2$ to $S^2$
    (`radialProj_tangentPlane_jacobian_det`, `radialProj_area_jacobian_ne_norm_of_ne`) and the
    equilateral triangle circumradius-squared identity (`equilateral_circumradius_sq`).

- **[`HybridCartogram.lean`](Papers/arxiv_2411_17129/HybridCartogram.lean)** (Sections 2, 5, 6):
  - Geographic longitude–latitude parametrization (`spherePoint`, `norm_spherePoint`), unit
    eastward and northward tangent frames (`eastBasis`, `northBasis`), and right-handedness
    (`cross_east_north_eq_spherePoint`).
  - Graticule Jacobian `graticuleJacobian` (`graticuleJacobian_det_eq_one_of_areaPreserving`) and
    coordinate-free rotational invariance characterization across the pole singularity
    (`pole_basis_invariance_iff`).
  - Derivation of the latitude-circle geodesic curvature $\theta'(0) = \tan\phi_0$ via both
    Gauss–Bonnet (`latitudeGeodesicCurvature_eq_tan`) and intrinsic Levi-Civita covariant
    differentiation on $S^2$ (`tauCeti_geodesicCurvature_latitudeCurve`), together with direct
    eastward frame rotation (`hasDerivAt_eastBasis_north_comp`).
  - Eastward and northward partial derivatives of $H(\mathbf{n}) R(u, v)$ and product rule for
    $\widetilde{K} = H(\mathbf{n}) R(u, v) K$ (`hasDerivAt_hybridEast`, `hasDerivAt_hybridNorth`,
    `hasDerivAt_hybridTransformMatrix`), hybrid distortion functionals (`hybridDistortionReal`,
    `hybridDistortion`), North Pole and Bering Strait antimeridian interruption penalties
    (`hybridInterruptionPenalty`, `hasFDerivAt_hybridInterruptionPenalty`), and multi-stage
    continuation weights (`stageErrorWeight`, `stageDistWeight`, `stageGradTol`).

## Scope & Verification

All formalized statements and proofs in this development are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 6 of `arXiv:2411.17129v1` also reports
empirical NumPy runtimes and benchmark error tables on world map meshes, which are experimental
measurements rather than mathematical theorems; all mathematical definitions, formulas, and error
bounds in Sections 2–7 are formalized, including a minor scaling-exponent discrepancy in Section 6
documented in `## Formalization Notes`.
