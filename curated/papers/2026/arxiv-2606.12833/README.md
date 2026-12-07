# A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation (`arXiv:2606.12833`)

Complete Lean 4 formalization of Shingyu Leung, *A Quaternion--BCH Framework for the Local
Accuracy of SIDER Interpolation* (`arXiv:2606.12833`, 2026-06-11).

## Scope

- **Scope**: Formalizes all mathematical definitions, algebraic identities, analytic Taylor and
  Baker--Campbell--Hausdorff (BCH) expansions, recursive order-raising steps, base SIDER-2
  estimates, all-order SIDER-$n$ local consistency theorems, and hierarchy corollaries from
  Sections 2--7 of `leu26_BCH_NoFormat.tex`, together with a
  concrete intended-domain non-vacuity witness on a smooth non-geodesic small circle on $S^2$.
- **Namespace isolation**: All declarations live inside `namespace Papers.arxiv_2606_12833` and are
  re-exported through `Papers/arxiv_2606_12833.lean`.

## Formalized Results & Module Map

| Source Reference (`leu26_BCH_NoFormat.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2 (Eq. (2.1)): pure unit quaternions $\mathbb{S} \subset \mathbb{H}_1$, geodesic distance vs. logarithm norm | `UnitQuaternion`, `UnitSphereTwo`, `sphereToQuat`, `quatToSphere`, `sphericalDist_sphereToUnitQuat`, `unitLog`, `slerp`, `slerp_mem_imaginaryUnitSphere`, `slerp_two`, `reflect_slerp`, `slerp_half_reflect`, `norm_siderLogError_eq_sphericalDist` | `Papers/arxiv_2606_12833/QuaternionGeometry.lean` |
| Section 2 (Eq. (2.2), Eq. (2.3)): SIDER-2 and recursive SIDER-$k$ schemes | `sider2`, `sider2_zero`, `sider2_one`, `sider2_one_of_norm_sub_lt`, `sider2_two`, `sider2_mem_imaginaryUnitSphere`, `sider`, `sider_two`, `sider_succ_of_ge_two`, `siderCurve`, `siderLogError` | `Papers/arxiv_2606_12833/QuaternionGeometry.lean` |
| Section 3 (Lemma 4.2, Lemma 4.3): nodal polynomials $\Pi_k(\xi)$, Neville identities, degree-filtered sequences, filtered finite differences, Hadamard nodal division | `nodalPoly`, `nodalVal`, `nodalPoly_neville_left`, `nodalPoly_neville_right`, `IsDegreeFiltered`, `HasFilteredDividedErrorForm`, `shiftDiffDivX`, `isDegreeFiltered_shiftDiffDivX`, `hasFilteredDividedErrorForm_of_isDegreeFiltered_of_eval_zero` | `Papers/arxiv_2606_12833/FilteredCalculus.lean` |
| Section 3 & Section 5: local $C^\infty$ Hadamard division along smooth sections, nodal factor extraction, uniform $\theta$-interval bounds | `exists_contDiffAt_sub_smul_of_vanish`, `exists_contDiffAt_h_smul`, `exists_contDiffAt_nodal_smul`, `exists_bound_uniform_on_Icc`, `exists_sub_zero_bound_uniform_on_Icc`, `eq_at_zero_of_nodal_smul_isBigO` | `Papers/arxiv_2606_12833/SmoothHadamard.lean` |
| Section 4 (Lemma 3.1, Lemma 3.2, Lemma 3.3): local BCH logarithm of SLERP, cubic commutator remainder bound, affine stability | `bch`, `bchSlerp`, `bchSlerpRem`, `exists_delta_unitLog_slerp_eq_bchSlerp`, `eventually_unitLog_inv_mul_slerp_eq_bchSlerp`, `isBigO_bchSlerpRem_cube`, `bchSlerp_affine_stability_uniform`, `isBigO_bchSlerpRem_of_isBigO`, `bchSlerp_smul_eq_affine` | `Papers/arxiv_2606_12833/BchSlerp.lean` |
| Section 4 (Lemma 3.4): formal exponential/logarithm/BCH series in `PowerSeries (FreeAlgebra ℚ (Fin 2))` and Dynkin--Specht--Wever commutator grading | `formalExp`, `formalLogOneAdd`, `formalBch`, `formalBchSlerp`, `formalBchSlerpRem`, `coeff_formalBchSlerp_lt_four_mul`, `exists_bchSlerp_formal_expansion_bound` | `Papers/arxiv_2606_12833/FormalBch.lean` |
| Section 4 (Lemma 6.1): degree-saving calculus and closure of the nonlinear BCH remainder under filtered divided-error forms | `HasDegreeSaving`, `hasDegreeSaving_shift_diff`, `hasFilteredDividedErrorForm_formalBchSlerpRem` | `Papers/arxiv_2606_12833/FormalLieStructure.lean` |
| Section 6 (Eq. (6.1), Lemma 6.2 formal): Neville finite-difference cancellation and formal order raising | `affine_sider_step_eq_neville`, `hasFilteredDividedErrorForm_sider_step` | `Papers/arxiv_2606_12833/FormalOrderRaising.lean` |
| Section 6 (Lemma 6.2 analytic): analytic recursive order raising for $k \ge 3$ | `IsLocalDividedError`, `exists_isLocalDividedError_sider_succ` | `Papers/arxiv_2606_12833/OrderRaising.lean` |
| Section 5 (Eq. (5.1)): left-trivialized logarithmic Taylor expansion, sphere invariance, and local BCH expansions | `curveQuat`, `logData`, `logTaylorCoeff`, `contDiffAt_logData`, `isBigO_logData_sub_taylorSum`, `siderCurve_mem_imaginaryUnitSphere`, `siderLocalError`, `siderLocalError_diag`, `sider2Bch`, `affSider2_taylor3`, `eventually_siderLocalError_two_eq_sider2Bch`, `eventually_siderLocalError_succ_eq_bchSlerp`, `eventually_siderLocalError_two_nodal_zero` | `Papers/arxiv_2606_12833/SiderLogExpansion.lean` |
| Section 5 (Proposition 5.1): SIDER-2 filtered divided-error base estimate and $O(\lvert h \rvert^3)$ spherical distance bound | `isBigO_siderLocalError_two_leading`, `exists_isLocalDividedError_siderLocalError_two`, `sphericalDist_siderCurve_le_of_isLocalDividedError`, `sider2_base_estimate` | `Papers/arxiv_2606_12833/Sider2Base.lean` |
| Section 7 (Theorem 7.1, Corollary 7.2): all-order local consistency $d_{S^2}(\gamma(\theta h), P_i^{[n]}(\theta; h)) = O(\lvert h \rvert^{n+1})$, SIDER-2/3/4 hierarchy, and small-circle witness | `exists_isLocalDividedError_siderLocalError_on_Icc`, `sider_all_order_consistency`, `sider_all_order_consistency_stencil`, `sider_hierarchy_corollary`, `smallCircleCurve`, `sider_nonvacuity_small_circle` | `Papers/arxiv_2606_12833/AllOrderConsistency.lean` |

## Canonical Carriers & Upstream Reuse

- **Quaternions & Unit 2-Sphere**: `Quaternion ℝ` (`ℍ` from `Mathlib.Analysis.Quaternion`),
  `Quaternion.imaginaryUnitSphere` (`PaperLib.Analysis.Quaternion.AxialSphere`),
  `Metric.sphere (0 : ℍ) 1`, `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, and
  `Metric.sphericalDist` (`PaperLib.Geometry.Sphere.VoronoiComparison`).
- **Exponential, Logarithm & Local BCH Analyticity**: `NormedSpace.exp`
  (`Mathlib.Analysis.Normed.Algebra.QuaternionExponential`), `NormedSpace.log`
  (`TauCeti.Analysis.Normed.Algebra.Logarithm.Basic`), and
  `NormedSpace.analyticAt_localBCH_representative` (`TauCeti.Analysis.Normed.Algebra.BCH.Local`).
- **Calculus, Parametric Integrals & Free Lie Algebra**: `TauCeti.contDiffOn_integral_smul_of_contDiffOn`
  (`TauCeti.Analysis.Calculus.ParametricIntegral`), `TauCeti.intervalIntegral_eq_integral_unitInterval`
  (`TauCeti.MeasureTheory.Constructions.UnitInterval`),
  `LieAlgebra.DynkinSpechtWever.degreeDeriv` (`PaperLib.Algebra.Lie.DynkinSpechtWever`),
  `FreeAlgebra ℚ (Fin 2)`, and `PowerSeries`.

## Formalization Notes

- **Source analyzed**: Shingyu Leung, *A Quaternion--BCH Framework for the Local Accuracy of
  SIDER Interpolation*, `arXiv:2606.12833` (2026-06-11), compiled LaTeX source
  `leu26_BCH_NoFormat.tex`.
- **Formalization notes**: None. All definitions, lemmas, propositions, theorems, and corollaries
  in the compiled source hold as stated when accompanied by the paper's standing smoothness and
  small-step locality assumptions.
- **Standing-assumption formalization notes**:
  - The paper's phrase "sufficiently smooth" (Proposition 5.1, Theorem 7.1)
    is formalized as `ContDiff ℝ ∞ (curveQuat γ)`, which guarantees arbitrary-order Taylor
    expansions for all levels $n \ge 2$.
  - The small-stencil condition (Assumption 2.1) ensuring all stencil points and
    intermediate SLERP iterates lie in a common normal neighborhood without antipodal pairs is
    discharged automatically for $|h| < h_0$ (with $h_0 > 0$ depending on $n$, $\gamma$, and the
    bounded interval $[a, b]$) by continuity of $\gamma$ and the local BCH radius of SLERP.

## Source & Attribution

- **Title**: *A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation*
- **Author**: Shingyu Leung
- **Source**: `arXiv:2606.12833` (2026-06-11), <https://arxiv.org/abs/2606.12833> (`leu26_BCH_NoFormat.tex`)
- **Original Copyright**: Copyright (c) 2026 Shingyu Leung
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Modifications / Attribution Notice**: Adapted (AI-generated Lean 4 formalization) from the source paper above; mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by the original author is implied.
