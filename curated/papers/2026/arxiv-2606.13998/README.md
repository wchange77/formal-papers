# Formalization of *Analytic First Derivatives of SIDER Interpolation* (`arXiv:2606.13998`)

This directory contains a Lean 4 formalization of Shingyu Leung's preprint
*Analytic First Derivatives of SIDER Interpolation* (`arXiv:2606.13998`), verified in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All mathematical formulas, recursive derivative identities, and spherical tangency statements in
the compiled LaTeX source (`leu26_NoFormat.tex`, Shingyu Leung,
*"Analytic First Derivatives of SIDER Interpolation"*, `arXiv:2606.13998`) hold as stated under
the manuscript's standing nondegeneracy and locality assumptions (non-antipodality of SLERP
endpoint pairs, distinctness when dividing explicitly by `sin θ` versus the equal-endpoint
limiting derivative, positive consecutive inner-product sums for quadratic midpoint interpolation,
and non-degenerate physical interval lengths `T₀ ≠ Tₙ`).

## Source & Attribution

- **Title**: Analytic First Derivatives of SIDER Interpolation
- **Author**: Shingyu Leung (Department of Mathematics, Hong Kong University of Science and
  Technology)
- **Source**: [https://arxiv.org/abs/2606.13998v2](https://arxiv.org/abs/2606.13998v2)
  (`arXiv:2606.13998v2`, submitted 2026-06-12, updated 2026-06-15)
- **Copyright**: Copyright © 2026 Shingyu Leung (retained under the Creative Commons license)
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, the source work and this adaptation
  are provided "as-is" without representations or warranties of any kind.
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2606_13998.lean`,
  `Papers/arxiv_2606_13998/*.lean`) and accompanying documentation (`README.md`) are
  an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: The original author does not endorse this formalization or
  adaptation.

## Scope

The formalization develops the underlying `sinc`-regularized SLERP, spherical logarithm, and total
SLERP derivative calculus in `PaperLib.Geometry.Sphere.Slerp` and
`PaperLib.Geometry.Sphere.SlerpDeriv` over arbitrary real inner product spaces `E` on
`Metric.sphere (0 : E) 1`, and then formalizes the mathematical constructions and theorems of
Sections 2–8 of the paper in `Papers.arxiv_2606_13998` (under namespace `Papers.arxiv_2606_13998.Sider`):

- **Section 2 (SLERP & SIDER background)**: `Metric.slerp`, `Metric.sphereLog`, `Metric.slerpDeriv`,
  `Metric.hasDerivAt_slerp` (covering both distinct and coinciding moving endpoints), quadratic
  `Sider.sider2`, recursive `Sider.sider`, and node interpolation `Sider.sider_node_eq`.
- **Section 3 (General first-derivative recursion)**: `Sider.siderDeriv`, analytic differentiation
  `Sider.hasDerivAt_sider` and `Sider.deriv_sider`, the interior-node chain-rule formula
  `Sider.siderDeriv_interior_node`, and the left/right endpoint formulas `Sider.siderDeriv_zero`
  and `Sider.siderDeriv_one`.
- **Section 4 (Middle-point derivatives)**: index-coordinate curve `Sider.siderIndexCurve` and
  derivative `Sider.siderIndexDeriv`, `Sider.hasDerivAt_siderIndexCurve`, and general and
  explicit (`n = 2, 3, 4`) middle-point derivative formulas.
- **Section 5 (Intrinsic spherical tangency)**: `Metric.inner_slerp_slerpDeriv_eq_zero`,
  `Sider.inner_sider_siderDeriv_eq_zero`, `Sider.siderDeriv_node_mem_sphereTangentSpace`, and
  `Sider.siderIndexDeriv_middle_mem_sphereTangentSpace`.
- **Section 6 (Explicit SIDER2, SIDER3, and SIDER4 formulas)**: `Sider.siderDeriv2_eq_explicit`,
  `Sider.siderDeriv2_zero`, `Sider.siderDeriv2_one`, `Sider.siderDeriv2_half`,
  `Sider.siderDeriv3_eq`, `Sider.siderDeriv3_zero`, `Sider.siderDeriv3_one_third`,
  `Sider.siderDeriv3_two_thirds`, `Sider.siderDeriv3_one`, `Sider.siderDeriv4_eq`, and
  `Sider.siderDeriv4_half`.
- **Section 7 (Nonsingularity & physical scaling)**: recursive non-antipodality
  `Sider.IsSiderNonsingular`, open-hemisphere and chordal-cap sufficiency theorems, and
  physical-interval scaling `Sider.siderPhysicalCurve` / `Sider.hasDerivAt_siderPhysicalCurve`.
- **Section 8 (Numerical example)**: defines the exact latitude-longitude test dataset
  `Sider.sec8Data` on `S² ⊂ ℝ³` (plotting/visualization figures themselves are outside Lean's
  scope) and proves `Sider.sider234_euclideanFinThree_joint_witness`, establishing simultaneous
  non-degeneracy, interpolation, `HasDerivAt`, explicit derivative identities, and spherical
  tangency across orders `2`, `3`, and `4` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_13998.lean` | Umbrella module re-exporting all paper modules |
| `Papers/arxiv_2606_13998/Sider.lean` | `sider2`, `sider`, `IsSiderNonsingular`, interpolation, and cap sufficiency |
| `Papers/arxiv_2606_13998/Derivative.lean` | `siderDeriv`, `hasDerivAt_sider`, node/endpoint/middle-point formulas, tangency |
| `Papers/arxiv_2606_13998/Examples.lean` | Explicit SIDER2/3/4 formulas, `sec8Data`, and joint `S² ⊂ ℝ³` witnesses |
| `## Formalization Notes` | Formalization notes and source discrepancy record (`None.`) |
